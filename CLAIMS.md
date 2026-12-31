# Claim map for [certXiv:2612.00233v1](https://certxiv.org/abs/certxiv:2612.00233v1)

[Published PDF](https://certxiv.org/pdf/certxiv:2612.00233v1.pdf) · [Repository PDF](publication/price-certificates.pdf) · [Edition-specific JSON](publication/certxiv-v1-claims.json) · [Verification record](checks/RESULTS.md) · [certXiv claim evidence](https://certxiv.org/api/v1/papers/certxiv:2612.00233/editions/1/evidence)

Each key identifies one exact passage of Section 13 and one named Lean theorem. Declaration names below are relative to the namespace `LatticeStagePrices`. Click a name to open its proof. The JSON spells out the hypotheses and logical dependencies. Background citations give context for the mathematical argument.

| Main result | Scope of the Lean proof |
| --- | --- |
| Theorems 1.1 and 8.4 | Edge and exposed-stage budgets are characterized by the cross test on feasible pairs. |
| Theorem 8.2 | Jointly attained endpoints and an exact cover imply the reduction for all lists and enlargement-monotone objectives. |
| Theorem 8.5 | A packing of closed trimmed intervals determines the budget at optimal clearance. |
| Theorems 1.2 and 8.8 | Finite abelian subgroup matching gives the certificate bound and an optimally robust exposing list under the stated score and secant hypotheses. |

Sections 2, 5 and 6 give the written passage from Euclidean lattices to these models. The records, joint attainment, covering list of group representatives and checks of trivial and full traces must be supplied. The project does not formalize the entropy experiment, the projective classification, metric separation, or the numerical calculation of Section 9.

## Ordered stages, reduction and finite tables

| Key | Statement under the listed assumptions | Lean theorem |
| --- | --- | --- |
| margin | The excess score of a competitor is bounded below by the incoming price margin times rank lost at the meet plus the outgoing margin times rank gained at the join. | [`Stage.margin`](LatticeStagePrices/Stage.lean) |
| closed | The stage minimizes cost minus price times rank exactly between the two extremal secants, including endpoints. | [`Stage.optimal_iff`](LatticeStagePrices/Stage.lean) |
| strict | The stage uniquely minimizes the score exactly between the two extremal secants, excluding endpoints. | [`Stage.unique_iff`](LatticeStagePrices/Stage.lean) |
| attain | The largest left and smallest right scores in one retained rectangle occur together as endpoints of a realization. | [`Model.rectangle_attained`](LatticeStagePrices/Reduction.lean) |
| cover | Every realization has a retained rectangle whose left endpoint is at least its own and whose right endpoint is at most its own. | [`Model.covered`](LatticeStagePrices/Reduction.lean) |
| reduction | The minimum of an enlargement-monotone objective on realized endpoint pairs exists and equals its minimum on rectangle pairs. | [`Model.reduction`](LatticeStagePrices/Reduction.lean) |
| gap | The minimum rectangle width is the least realized width. | [`Model.joint_gap`](LatticeStagePrices/Reduction.lean) |
| positive | Every realization has positive width exactly when the minimum rectangle width is positive. | [`Model.forced_iff`](LatticeStagePrices/Reduction.lean) |
| hits | A finite set hits all realized open intervals exactly when it hits all rectangle intervals. | [`Model.hits_iff`](LatticeStagePrices/Reduction.lean) |
| minimal | The minimal realized endpoint pairs are precisely the minimal rectangle pairs under enlargement. | [`Model.minimal_iff`](LatticeStagePrices/Selection.lean) |
| clearance | For each nonempty finite price set, the least realized best signed margin equals the minimum best margin over rectangles. | [`Model.clearance_reduction`](LatticeStagePrices/Reduction.lean) |
| half | The clearance of any nonempty finite set is at most half the least width. | [`Model.clearance_le_half`](LatticeStagePrices/Reduction.lean) |
| midpoints | The set of all rectangle midpoints has clearance equal to half the least width. | [`Model.midpoint_optimal`](LatticeStagePrices/Reduction.lean) |
| count | There are at most as many distinct midpoints as retained rectangles. | [`Model.midpoint_card`](LatticeStagePrices/Reduction.lean) |
| piercing | There exist a finite hitting set and a pairwise disjoint subfamily with the same cardinality. | [`Piercing.exists_equal`](LatticeStagePrices/Piercing.lean) |
| packing | Every pairwise disjoint subfamily has size bounded by the size of every hitting set. | [`Piercing.packing_le_hits`](LatticeStagePrices/Piercing.lean) |
| tolerance | A budget permits signed margin strictly above a specified value in each realization exactly when all packings of the corresponding trimmed rectangle intervals fit the budget. | [`Model.budget_at_margin`](LatticeStagePrices/Selection.lean) |
| edges | A finite set exposes the proposed stage throughout the family exactly when it hits every optimized open edge interval. | [`Model.exposes_iff_edges`](LatticeStagePrices.lean) |
| budget | At most n prices suffice exactly when n rectangles within the strict score inequality cover every edge. Empty rectangles are allowed. | [`Model.exposing_budget`](LatticeStagePrices.lean) |
| shortest | A shortest exposing set and a largest disjoint family of rectangle intervals have equal size, bounded by the number of retained rectangles. | [`Model.shortest_exposing_list`](LatticeStagePrices.lean) |
| coloring | A joint configuration exists exactly when some single coloring passes both local tests. | [`Coloring.joint_iff`](LatticeStagePrices/Coloring.lean) |
| fits | Left acceptance implies that the row names inject into the positions at each level. | [`Coloring.fits_of_left`](LatticeStagePrices/Coloring.lean) |
| codes | The code count of a type is at most the product, over levels with g positions, of (1+g) to the power g. | [`Coloring.code_bound`](LatticeStagePrices/Coloring.lean) |
| tagged | Membership in some joint relation is equivalent to common acceptance of a tagged code. | [`Coloring.tagged_iff`](LatticeStagePrices/Coloring.lean) |
| sum | The number of tagged codes is bounded by the sum of the position products across types. | [`Coloring.tagged_bound`](LatticeStagePrices/Coloring.lean) |
| optimal | A nonempty price set within the sum bound attains half the least width as its worst signed margin. No nonempty finite competitor improves it. | [`Transfer.optimal_prices`](LatticeStagePrices/Transfer.lean) |
| finite | Some set with size at most the sum bound hits every realized open interval. | [`Transfer.finite_prices`](LatticeStagePrices/Transfer.lean) |

## Feasible edges and cross comparisons

| Key | Statement under the listed assumptions | Lean theorem |
| --- | --- | --- |
| conflict | The two edge intervals are disjoint exactly when one opening is at least the opposite closing. | [`Threshold.conflict_iff`](LatticeStagePrices/Obstruction.lean) |
| edge-obstructions | At most n prices hit all required edges exactly when every set of edges with pairwise failed cross comparisons has size at most n. | [`Threshold.obstruction_budget`](LatticeStagePrices/Obstruction.lean) |
| cover-obstructions | At most n rectangles in the strict threshold relation cover the required pairs exactly when every pairwise conflicting set of required pairs has size at most n. | [`Threshold.cover_iff_obstructions`](LatticeStagePrices/Obstruction.lean) |
| obstruction-budget | A budget of n prices permits unique minimization across the family exactly when every set of pairwise conflicting feasible edges has size at most n. | [`Model.obstruction_budget`](LatticeStagePrices.lean) |

## Optimal clearance

| Key | Statement under the listed assumptions | Lean theorem |
| --- | --- | --- |
| closed-packing | Every packing of closed real intervals has cardinality at most that of any hitting set. | [`Closed.packing_le_hits`](LatticeStagePrices/Closed.lean) |
| closed-piercing | There exist a hitting set and a disjoint subfamily of closed intervals of equal size. | [`Closed.exists_equal`](LatticeStagePrices/Closed.lean) |
| weak-trim | A nonempty finite price set reaches a weak clearance target exactly when it intersects all closed rectangle intervals trimmed at that target. | [`Model.clearance_ge_iff`](LatticeStagePrices/Closed.lean) |
| shortest-optimal | A shortest nonempty price set attaining half the least width and a largest packing of the closed half-width trims have equal size, bounded by the rectangle count. | [`Model.shortest_optimal_list`](LatticeStagePrices/Closed.lean) |
| optimal-budget | The budget for attaining half the least width is feasible exactly when it bounds every disjoint family of rectangle intervals closed and trimmed by half the least width. | [`Model.optimal_budget`](LatticeStagePrices/Closed.lean) |
| optimal-exposure | At most n prices suffice for strict exposure and best worst realized margin simultaneously exactly when every packing of the closed optimal trims has size at most n. | [`Model.optimal_exposing_budget`](LatticeStagePrices.lean) |

## Subgroup matching and price selection

| Key | Statement under the listed assumptions | Lean theorem |
| --- | --- | --- |
| transport | Transport by a common additive isomorphism preserves the cardinality of the intersection of the mapped left subgroup and the right subgroup. | [`Subgroups.transport`](LatticeStagePrices/Subgroups.lean) |
| matching | One isomorphism matching the prescribed intersection orders exists exactly when some representative admits both placements with matching reports. | [`Subgroups.matching_iff`](LatticeStagePrices/Subgroups.lean) |
| subgroup-colors | Records match exactly when they accept a common tagged coloring of actual subgroups. | [`Subgroups.certificate_iff`](LatticeStagePrices/Subgroups.lean) |
| subgroup-count | The number of tagged subgroup codes is bounded by the sum over the supplied group representatives of the products of (1+t)^t over interior orders, with t the subgroup count at that order. | [`Subgroups.certificate_bound`](LatticeStagePrices/Subgroups.lean) |
| subgroup-optimum | Some nonempty price set within the subgroup bound attains half the least realized width as its worst margin. No nonempty finite competitor improves this value. | [`Subgroups.optimal_prices`](LatticeStagePrices/Subgroups.lean) |
| subgroup-hits | A price set of size at most the subgroup bound hits every realized open interval. | [`Subgroups.finite_prices`](LatticeStagePrices/Subgroups.lean) |
| subgroup-exposure | A single list within the subgroup bound achieves both unique minimization in each realization and the largest possible worst signed margin, half the least realized width. | [`Subgroups.exposing_prices`](LatticeStagePrices.lean) |
