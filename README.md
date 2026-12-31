# Finite price certificates for canonical lattice stages

**Pauli Rikula · 31 December 2026**

[certXiv:2612.00233v1](https://certxiv.org/abs/certxiv:2612.00233v1) · [Published PDF](https://certxiv.org/pdf/certxiv:2612.00233v1.pdf) · [Cite this article](https://certxiv.org/cite/certxiv:2612.00233v1.bib) · [Proof revision](https://github.com/kummahiih/lattice-stage-price-certificates-lean/tree/9cc25730768f540dcaecfee4206e2d78d1450c36)

[Repository PDF](publication/price-certificates.pdf) · [LaTeX](publication/price-certificates.tex) · [References](publication/price-certificates.bib) · [Claim map](CLAIMS.md) · [Claims JSON](publication/certxiv-v1-claims.json)

Several lattices can agree on all coordinate counts. They can even agree that a particular subspace must appear in the canonical filtration while disagreeing about which price makes it the unique winner. How short can a single list of prices be if each lattice only needs one successful price from the list?

Theorems 1.1 and 1.2 give two answers. A shortest list has the same size as a largest set of feasible pairs that cannot share a price, two at a time. The order of the finite abelian boundary alone bounds the list size. Theorem 8.5 also finds the fewest prices attaining the best worst clearance. In Section 9 the compatibility relation needs 81 rectangles, yet the unique shortest list with optimal clearance has two prices.

## Where to start

| Question | Paper | Lean proof |
| --- | --- | --- |
| When does one price expose the stage? | Section 2 | [Attained secants](LatticeStagePrices/Stage.lean) |
| What proves that fewer prices cannot work? | Theorems 1.1 and 8.4 | [Cross comparisons](LatticeStagePrices/Obstruction.lean) |
| What changes if we maximize the margin? | Theorem 8.5 | [Closed intervals](LatticeStagePrices/Closed.lean) |
| How can both sides use a single group identification? | Theorems 1.2 and 8.8 | [Subgroup matching](LatticeStagePrices/Subgroups.lean) |

## Replay

Install [Elan](https://lean-lang.org/install/) and use Bash and Python 3.9 or later. Run these commands in the repository root. The first run downloads the pinned Lean and Mathlib dependencies.

```bash
lake exe cache get
bash replay.sh
```

The root project is discoverable by its `lean-toolchain` and `lakefile.toml`. Its default target imports all eleven proof modules. The script runs the build, checks theorem dependencies and the publication files, replays the kernel and compares both module lists with the source files.

- [certXiv TCB-0 replay for version 1](https://certxiv.org/objects/verifications/job-93df9e1e7fc2/2GILLFPQSNCMHOX7DZKJIVDUQS/report.json) · [Claim evidence](https://certxiv.org/api/v1/papers/certxiv:2612.00233/editions/1/evidence)
- [Verification record](checks/RESULTS.md)
- [Theorems connecting the bounds to strict minimization](LatticeStagePrices.lean)
- [Article files and build instructions](publication/README.md)

## Scope

The ordered model assumes attained extremal slopes. The compatibility model assumes an exact rectangle cover and jointly attained adverse scores. The project constructs a cover from local tables and specializes it to actual subgroup intersections. It assumes the record construction and the interpretation of the endpoint scores. The paper proves or cites the geometric, probabilistic and representation-theoretic inputs. See Section 13 for the boundary of the formal statements.

The audit and replay scripts adapt the earlier verification projects. Their [MIT notice](checks/LICENSE) is retained. The local verification record is separate from an external journal replay.
