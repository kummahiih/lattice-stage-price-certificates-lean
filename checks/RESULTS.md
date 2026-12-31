# Verification record for edition 1

## Independent certXiv replay

The [journal replay](https://certxiv.org/objects/verifications/job-93df9e1e7fc2/2GILLFPQSNCMHOX7DZKJIVDUQS/report.json) earned **TCB-0** for [version 1](https://certxiv.org/abs/certxiv:2612.00233v1) at [`9cc25730768f`](https://github.com/kummahiih/lattice-stage-price-certificates-lean/tree/9cc25730768f540dcaecfee4206e2d78d1450c36) using Lean 4.35.0. The kernel checked the declarations for all 44 entries in the [author’s claim map](../CLAIMS.md). The [edition evidence](https://certxiv.org/api/v1/papers/certxiv:2612.00233/editions/1/evidence) lists 52 checked entries in total, including eight additional Lean declarations. Each check covers the named formal statement. Section 13 explains the assumptions needed for its mathematical interpretation.

## Local verification

Local run on 31 December 2026, Linux x86-64. The command `bash replay.sh` completed successfully. The Lean release was 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib was pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The manifest fixes the transitive dependencies.

| Module in LatticeStagePrices | Content | Theorem declarations | Kernel replay |
| --- | --- | ---: | --- |
| Stage | Score margin and price intervals | 12 | Passed |
| Reduction | Attained pairs, gaps, hits and clearance | 42 | Passed |
| Piercing | Open interval packing and hitting | 6 | Passed |
| Selection | Minimal pairs, optimal list and strict tolerance | 3 | Passed |
| Threshold | Price budget and covers within the strict inequality | 4 | Passed |
| Coloring | Common table certificates and counting | 12 | Passed |
| Transfer | From tagged tables to price sets | 16 | Passed |
| Obstruction | Cross comparisons and the exact lower certificate | 3 | Passed |
| Closed | Closed intervals and the shortest optimal list | 7 | Passed |
| Subgroups | Matching isomorphisms, code count and price bound | 19 | Passed |
| Root | Unique minimizers, both budgets and the combined subgroup bound | 6 | Passed |
| **Total** | **Eleven modules** | **130** | **Passed** |

The count includes generated and private theorem declarations. The axiom audit found only `propext`, `Quot.sound` and `Classical.choice`. It rejected any project axiom and compared the audited module names against the source list. Lean's `leanchecker` replayed the same list. The checker script itself is outside the proof library.

The [44 mapped statements](../CLAIMS.md) have distinct theorem names and unique exact passages in the submitted TeX. The mapping passed the [claim schema](claim-schema.json) from [certXiv OpenAPI](https://certxiv.org/api/openapi.json) and the additional dependency, text and byte checks. All 16 bibliography entries are cited. Checksums bind the four submission files and a byte-identical short filename for the claims. Rebuilding the PDF on another TeX installation can change its binary digest.

These checks establish the abstract Lean theorems under their stated hypotheses. Matching a name and a quotation does not verify their mathematical interpretation. Section 13 lists the written applications and the remaining formal assumptions.
