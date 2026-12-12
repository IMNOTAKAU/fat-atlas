"""Read public Fat receipts, recheck them, and materialize the static registry."""

import argparse
import json
import re
from pathlib import Path
from urllib.parse import urlparse

from fat import certificate
from fat.__main__ import verify
from fat.registry import reproduce, validate

ROOT = Path(__file__).resolve().parent
RECORDS = ROOT / "records"
PUBLIC = ROOT / "docs"
CORE = {
    "title",
    "repo",
    "revision",
    "focus",
    "study",
    "study_sha256",
    "report_sha256",
    "fat",
}
STATES = {"supported", "contradicted", "inconclusive"}


def write(path, body, check):
    raw = body.encode()
    if check:
        if path.read_bytes() != raw:
            raise ValueError(f"regenerate {path.name}")
    else:
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(raw)


def encoded(obj):
    return (
        json.dumps(obj, ensure_ascii=False, allow_nan=False, sort_keys=True, indent=2)
        + "\n"
    )


def ingest(receipt, identifier, topic, summary, previous=None):
    if not re.fullmatch("FAT-[0-9]{6}", identifier):
        raise ValueError("expected FAT-000001 style ID")
    if set(receipt) != CORE:
        raise ValueError("unexpected submission fields")
    validate(receipt)
    if not topic.strip() or not summary.strip():
        raise ValueError("topic and summary required")
    record = dict(
        receipt, id=identifier, topic=topic, summary=summary, previous=previous
    )
    RECORDS.mkdir(exist_ok=True)
    with (RECORDS / (identifier + ".json")).open(
        "x", encoding="utf8", newline="\n"
    ) as f:
        f.write(encoded(record))


def build(check=False):
    index = []
    seen = set()
    independent = json.loads((ROOT / "evidence.json").read_bytes())
    for file in sorted(RECORDS.glob("*.json")):
        record = json.loads(file.read_bytes())
        key = record["id"]
        if not re.fullmatch("FAT-[0-9]{6}", key) or key != file.stem or key in seen:
            raise ValueError("record ID mismatch")
        if record["previous"] and record["previous"] not in seen:
            raise ValueError("unknown preceding record")
        seen.add(key)
        report = reproduce(record)
        code = certificate(report)
        verify(code)
        claims = []
        for name, item in report["results"].items():
            rule = item["rule"]
            if item["verdict"] not in STATES:
                raise ValueError("unexpected verdict")
            statement = item.get("statement")
            if not statement:
                statement = (
                    "All listed dependencies hold."
                    if "all_of" in rule
                    else (
                        f"Share with {rule['column']} ≥ {rule['at_least']} exceeds {rule['above_pct']}% (minimum {rule['min_n']})."
                    )
                )
            claims.append(
                {
                    "id": name,
                    "statement": statement,
                    "verdict": item["verdict"],
                    "dependencies": rule.get("all_of", []),
                    "metrics": item.get("metrics"),
                    "rule": rule,
                }
            )
        evidence = independent.get(key, {"reproductions": [], "replications": []})
        if set(evidence) != {"reproductions", "replications"}:
            raise ValueError("separate reproduction and replication evidence required")
        for entries in evidence.values():
            if type(entries) != list:
                raise ValueError("expected evidence links")
            for url in entries:
                link = urlparse(url)
                if link.scheme != "https" or not link.hostname:
                    raise ValueError("invalid evidence link")
        item = dict(
            record,
            claims=claims,
            verdict=report["results"][record["focus"]]["verdict"],
            formal=True,
            **evidence,
        )
        index.append(item)
        write(PUBLIC / f"files/{key}.lean", code, check)
        write(PUBLIC / f"files/{key}.json", encoded(report), check)
        print(key, item["verdict"], len(claims), "checked")
    if not seen or independent.keys() - seen:
        raise ValueError("missing registry entries")
    write(
        PUBLIC / "index.json",
        json.dumps(index, ensure_ascii=False, allow_nan=False, separators=(",", ":"))
        + "\n",
        check,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--check", action="store_true")
    p.add_argument("--add", type=Path)
    p.add_argument("--id")
    p.add_argument("--topic")
    p.add_argument("--summary")
    p.add_argument("--previous")
    a = p.parse_args()
    if a.add:
        if a.check or not all([a.id, a.topic, a.summary]):
            p.error("supply --id --topic --summary without --check")
        ingest(json.loads(a.add.read_bytes()), a.id, a.topic, a.summary, a.previous)
    build(a.check)
