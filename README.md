# [Fat Atlas](https://imnotakau.github.io/fat-atlas/)

An open registry of findings checked with [Fat](https://github.com/IMNOTAKAU/fat). [Download the searchable index](https://imnotakau.github.io/fat-atlas/index.json). The website reads a single static JSON file and searches it locally. Each record links to a pinned revision owned by the researcher. The site stores the report and a standalone certificate. Researchers retain their original datasets.

## Submit a finding

Follow the [project guide](https://github.com/IMNOTAKAU/fat/blob/main/docs/projects.md). From a public project checkout with a GitHub origin and authenticated GitHub CLI, run:

```sh
fat publish study.fat --focus majority --title "My question" --submit
```

Omit `--submit` for a local draft. You can also paste that JSON into a [submission issue](https://github.com/IMNOTAKAU/fat-atlas/issues/new). No research code is executed from the submitted repository. Put the raw-data replication instructions in the repository README. Supply attribution and redistribution terms. Never publish sensitive records.

## Evidence

The headline verdict belongs to the selected primary claim. Expand any row on its finding page to inspect its rules, linked premises, and numerical evidence.

- **Lean checked** means the registry generated a certificate from the pinned input and verified its decision rules. A snapshot contains supplied measurements.
- **Computational reproduction** requires an independent party's public raw-data replay, with pinned code, inputs and outcomes. Rechecking an author's snapshot is insufficient.
- **Empirical replication** requires independent observations and a documented comparison under a compatible rule. Record disagreements as well as confirmations.

To challenge a finding or submit new evidence, open an issue with its permanent ID, specific claim and supporting links. Reviewers record evidence URLs under the appropriate entry in [evidence.json](evidence.json) using `reproductions` and `replications` arrays. Counts describe documented attempts regardless of outcome. Keep the prior ID when correcting a description. Changed science gets a new ID referencing the earlier entry.

## Review and mirror

Check the identity, licensing, scope, primary claim and statistical interpretation manually. Reject unsafe or private material. Use an isolated environment to review a submission. The registry accepts Fat receipts only. A maintainer saves the submitted JSON outside the repo and assigns the next unused six-digit ID.

```sh
python -m pip install -r requirements.txt
python registry.py --add ../receipt.json --id FAT-000004 --topic Ecology --summary "What the study found."
python registry.py --check
```

For a correction add `--previous FAT-000001`. Review and commit the record and generated files together. Run `python registry.py` to rebuild all public artifacts with the pinned Lean toolchain. CI compares the checked-in bytes with a fresh replay. GitHub Pages serves the docs directory. To mirror the site, copy that directory to any static host. The Git-tracked records are canonical. Archive primary data in a durable repository, since upstream GitHub availability can change.

## PostgreSQL

Install `psycopg[binary]` and set `ATLAS_DATABASE_URL` to your PostgreSQL database. Run `python database.py` to materialize the index, claim text search and dependency graph atomically. CI builds a fresh mirror and imports the data twice to check repeatability. The public site needs no live database credentials.

```sql
SELECT finding, id, verdict FROM atlas_claims
WHERE to_tsvector('english',statement) @@ plainto_tsquery('english','survival');
```

[Apache 2.0](LICENSE) covers code. Source data retain their original terms. For the initial findings see [Fat Labs](https://github.com/IMNOTAKAU/fat-labs) and the study-specific sources. The cancer statistics adapt [Errington et al.](https://doi.org/10.7554/eLife.71601) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Mouse records derive from [MPD:ITP1](https://phenome.jax.org/projects/ITP1), The Jackson Laboratory, RRID:SCR_003212.
