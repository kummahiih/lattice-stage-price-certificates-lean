# Finite price certificates for canonical lattice stages

**Pauli Rikula · 31 December 2026**

[Read the paper](publication/price-certificates.pdf) · [LaTeX](publication/price-certificates.tex) · [BibTeX](publication/price-certificates.bib) · [Claim map](CLAIMS.md) · [Claims JSON](publication/certxiv-v1-claims.json)

Several lattices can agree on all coordinate counts. They can even agree that a particular subspace must appear in the canonical filtration while disagreeing about which price makes it the unique winner. How short can a single list of prices be if each lattice only needs one successful price from the list?

Theorem 8.2 replaces all realizations by a finite family of open intervals. The shortest list has as many prices as the largest pairwise disjoint family of intervals. A list of midpoints attains the best possible worst clearance. In Section 9 the compatibility relation needs 81 rectangles and the stage needs two prices.

## Replay

Install [Elan](https://lean-lang.org/install/) and use Bash and Python 3.9 or later. Run these commands in the repository root. The first run downloads the pinned Lean and Mathlib dependencies.

```bash
lake exe cache get
bash replay.sh
```

The root project is discoverable by its `lean-toolchain` and `lakefile.toml`. Its default target imports all eight proof modules. The script runs the build, checks theorem dependencies and the publication files, replays the kernel and compares both module lists with the source files.

- [Local verification record](checks/RESULTS.md)
- [The three theorems connecting prices to unique minimizers](LatticeStagePrices.lean)
- [Article files and build instructions](publication/README.md)

## Scope

The ordered model assumes attained extremal slopes. The compatibility model assumes an exact rectangle cover and jointly attained adverse scores. A separate theorem constructs such a cover from abstract local tables. The paper proves or cites the geometric, probabilistic and representation-theoretic inputs. See Section 13 for the boundary of the formal statements.

The audit and replay scripts adapt the earlier verification projects. Their [MIT notice](checks/LICENSE) is retained. The local verification record is separate from an external journal replay.
