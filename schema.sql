CREATE TABLE IF NOT EXISTS atlas_findings (
    id text PRIMARY KEY,
    previous text REFERENCES atlas_findings(id),
    record jsonb NOT NULL,
    CHECK (record ->> 'id' = id)
);
CREATE TABLE IF NOT EXISTS atlas_claims (
    finding text REFERENCES atlas_findings(id),
    id text,
    statement text NOT NULL,
    verdict text NOT NULL CHECK (verdict IN ('supported','contradicted','inconclusive')),
    claim jsonb NOT NULL,
    PRIMARY KEY (finding, id)
);
CREATE TABLE IF NOT EXISTS atlas_edges (
    finding text,
    parent text,
    child text,
    PRIMARY KEY (finding,parent,child),
    FOREIGN KEY (finding,parent) REFERENCES atlas_claims(finding,id),
    FOREIGN KEY (finding,child) REFERENCES atlas_claims(finding,id)
);
CREATE INDEX IF NOT EXISTS atlas_statement ON atlas_claims USING gin(to_tsvector('english',statement));
CREATE INDEX IF NOT EXISTS atlas_child ON atlas_edges(finding,child);
CREATE INDEX IF NOT EXISTS atlas_metadata ON atlas_findings USING gin(record);
