"""Check this edition's source passages against the audited Lean declarations."""
from graphlib import TopologicalSorter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys


def require(test, detail):
    if not test:
        raise ValueError(detail)


def read(path):
    return path.read_text(encoding="utf-8")


def main(audit):
    folder = Path("publication")
    paper = folder / "price-certificates"
    source = read(paper.with_suffix(".tex"))
    # This edition has no verbatim environments or literal percent signs.
    require(r"\%" not in source, "Review TeX comment handling")
    tex = re.sub(r"%[^\n]*", "", source)
    require(not re.search(r"\bdraft\b", source, re.I), "Unfinished manuscript label")
    bib = read(paper.with_suffix(".bib"))
    keys = re.findall(r"^@\w+\{([^,]+),", bib, re.M)
    refs = {item.strip() for group in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", tex)
            for item in group.split(",")}
    require(keys and len(set(keys)) == len(keys), "Empty or duplicate bibliography")
    require(refs == set(keys), f"Unmatched citations or bibliography entries {refs ^ set(keys)}")
    labels = re.findall(r"\\label\{([^}]+)\}", tex)
    require(len(labels) == len(set(labels)), "Duplicate label")
    used = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex))
    require(used <= set(labels), f"Unresolved labels {used - set(labels)}")

    theorems = set(re.findall(r"^THEOREM (\S+)$", read(audit), re.M))
    schema = json.loads(read(Path("checks/claim-schema.json")))
    claims_path = folder / "certxiv-v1-claims.json"
    short_path = folder / "claims.json"
    require(short_path.read_bytes() == claims_path.read_bytes(), "Mismatched claims files")
    claims = json.loads(read(claims_path))
    claim_table = read(Path("CLAIMS.md"))
    require(isinstance(claims, list) and 0 < len(claims) <= schema["maxItems"], "Array size")
    item = schema["items"]
    graph, mapped = {}, set()
    for claim in claims:
        require(set(item["required"]) <= claim.keys() <= set(item["properties"]), "Claim fields")
        key = claim["key"]
        require(re.fullmatch(item["properties"]["key"]["pattern"], key), key)
        require(key not in graph, f"Duplicate key {key}")
        for field, value in claim.items():
            rule = item["properties"][field]
            if rule["type"] == "array":
                require(isinstance(value, list) and len(value) <= rule["maxItems"], key)
                require(all(isinstance(x, str) and x.strip() for x in value), key)
                require(len(value) == len(set(value)), key)
            elif rule["type"] == "string":
                require(isinstance(value, str) and value.strip(), key)
                require(len(value.encode("utf-8")) <= (1024 if field == "quote" else 4096), key)
            else:
                require(type(value) is int and value >= rule["minimum"], key)
        for field in ("references", "background"):
            require(set(claim.get(field, [])) <= refs, key)
        require(tex.count(claim["quote"]) == 1 and claim.get("occurrence", 1) == 1,
                f"Expected a unique literal passage for {key}")
        decl = claim["declaration"]
        require(decl in theorems and decl not in mapped, decl)
        require(decl.startswith("LatticeStagePrices.") and "._" not in decl, decl)
        name = decl.removeprefix("LatticeStagePrices.")
        entry = [row for row in claim_table.splitlines() if row.startswith(f"| {key} | ")]
        require(len(entry) == 1 and claim["statement"] in entry[0], f"Missing claim row {key}")
        link = re.search(r"\[`" + re.escape(name) + r"`\]\(([^)]+)\)", entry[0])
        require(link, f"Missing proof link for {key}")
        path = Path(link.group(1))
        require(path in [Path("LatticeStagePrices.lean"), *Path("LatticeStagePrices").glob("*.lean")],
                f"Invalid proof path for {key}")
        theorem = re.escape(name.rsplit(".", 1)[1])
        require(re.search(r"^theorem " + theorem + r"\b", read(path), re.M), f"Missing proof {decl}")
        mapped.add(decl)
        graph[key] = claim["dependencies"]
    require(all(set(ds) <= graph.keys() for ds in graph.values()), "Missing dependency")
    list(TopologicalSorter(graph).static_order())

    pdf = paper.with_suffix(".pdf").read_bytes()
    require(pdf.startswith(b"%PDF-") and len(pdf) < 25_000_000, "PDF header or size")
    files = [claims_path, short_path] + [paper.with_suffix(ext) for ext in (".bib", ".pdf", ".tex")]
    expected = [f"{sha256(f.read_bytes()).hexdigest()}  {f.name}" for f in files]
    require(sorted(read(folder / "SHA256SUMS").splitlines()) == sorted(expected), "Edition digests")
    print(f"PASS {len(graph)} unique passages and Lean theorems, acyclic dependencies, "
          f"{len(keys)} bibliography entries, labels and edition digests.")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
