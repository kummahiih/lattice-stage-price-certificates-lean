# Claims for edition 1

The [JSON array](publication/certxiv-v1-claims.json) pairs exact passages of Section 13 with Lean theorems. Each row gives the declaration relative to the namespace `LatticeStagePrices`. The link opens its defining module. See the JSON for the hypotheses and logical dependencies.

The geometric application needs a separate proof that the secants and the jointly attained endpoint model describe the lattices in question. Sections 2 and 4–9 give the mathematical arguments, including the use of earlier papers. The formal table test starts with local configurations and reports. The Lean proofs here do not construct them from groups or matroids, verify the numerical example, or certify the entire paper.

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
