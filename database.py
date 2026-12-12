"""Materialize an immutable PostgreSQL mirror in one transaction."""

import json
import os
from pathlib import Path

import psycopg
from psycopg.types.json import Jsonb

ROOT = Path(__file__).resolve().parent


def load(conn, records):
    conn.execute((ROOT / "schema.sql").read_text())
    for record in records:
        key = record["id"]
        meta = {k: v for k, v in record.items() if k != "claims"}
        prior = conn.execute(
            "SELECT record FROM atlas_findings WHERE id=%s", (key,)
        ).fetchone()
        if prior and any(
            prior[0][f] != meta[f]
            for f in ("study_sha256", "report_sha256", "repo", "revision", "focus")
        ):
            raise ValueError("cannot replace a registered finding")
        conn.execute(
            "INSERT INTO atlas_findings VALUES (%s,%s,%s) ON CONFLICT(id) DO UPDATE SET record=EXCLUDED.record",
            (key, meta["previous"], Jsonb(meta)),
        )
        with conn.cursor() as cur:
            cur.executemany(
                "INSERT INTO atlas_claims VALUES (%s,%s,%s,%s,%s) ON CONFLICT DO NOTHING",
                [
                    (key, c["id"], c["statement"], c["verdict"], Jsonb(c))
                    for c in record["claims"]
                ],
            )
            cur.executemany(
                "INSERT INTO atlas_edges VALUES (%s,%s,%s) ON CONFLICT DO NOTHING",
                [
                    (key, c["id"], d)
                    for c in record["claims"]
                    for d in c["dependencies"]
                ],
            )
        n = conn.execute(
            "SELECT count(*) FROM atlas_claims WHERE finding=%s", (key,)
        ).fetchone()[0]
        if n != len(record["claims"]):
            raise ValueError("claim count mismatch")
    print(
        "Findings, claims, edges:",
        conn.execute(
            "SELECT (SELECT count(*) FROM atlas_findings), (SELECT count(*) FROM atlas_claims), (SELECT count(*) FROM atlas_edges)"
        ).fetchone(),
    )


if __name__ == "__main__":
    with psycopg.connect(os.environ["ATLAS_DATABASE_URL"]) as conn:
        load(conn, json.loads((ROOT / "docs/index.json").read_bytes()))
