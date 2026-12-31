module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin

/-!
# Price lists and rectangles inside a threshold relation

An interval is attached to each edge of a bipartite graph. A single price
covers a product of two sets of vertices. Conversely, when every pair in a
finite rectangle has strictly ordered endpoints, one price works on the
entire rectangle. Such a rectangle need not consist of edges.
-/

@[expose] public section

namespace LatticeStagePrices.Threshold

variable {X Y W : Type*}

/-- Every edge has an interval containing at least one of the listed prices. -/
def Hits (edge : X → Y → Prop) (a : X → ℝ) (b : Y → ℝ) (S : Finset ℝ) : Prop :=
  ∀ x y, edge x y → ∃ t ∈ S, a x < t ∧ t < b y

variable {edge : X → Y → Prop} {a : X → ℝ} {b : Y → ℝ}

/-- The largest left and smallest right endpoints in a nonempty rectangle
occur together. An empty rectangle places no restriction on the price. -/
theorem rectangle_iff {A : Finset X} {B : Finset Y} :
    (∀ x ∈ A, ∀ y ∈ B, a x < b y) ↔
      ∃ t : ℝ, ∀ x ∈ A, ∀ y ∈ B, a x < t ∧ t < b y := by
  constructor
  · intro inside
    rcases A.eq_empty_or_nonempty with rfl | ha
    · exact ⟨0, by simp⟩
    rcases B.eq_empty_or_nonempty with rfl | hb
    · exact ⟨0, by simp⟩
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image A a ha
    obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image B b hb
    obtain ⟨t, hlt, htu⟩ := exists_between (inside x hx y hy)
    exact ⟨t, fun i hi j hj => ⟨(hmax i hi).trans_lt hlt, htu.trans_le (hmin j hj)⟩⟩
  · rintro ⟨t, h⟩ x hx y hy
    exact (h x hx y hy).1.trans (h x hx y hy).2

variable {domains : Finset W} {A : W → Finset X} {B : W → Finset Y}

/-- One price per covering rectangle suffices if all cross pairs in each
rectangle lie inside the threshold relation. Repeated prices count once. -/
theorem list_of_cover
    (cover : ∀ x y, edge x y → ∃ w ∈ domains, x ∈ A w ∧ y ∈ B w)
    (inside : ∀ w ∈ domains, ∀ x ∈ A w, ∀ y ∈ B w, a x < b y) :
    ∃ S : Finset ℝ, Hits edge a b S ∧ S.card ≤ domains.card := by
  classical
  have pick : ∀ w : domains, ∃ t : ℝ, ∀ x ∈ A w.val, ∀ y ∈ B w.val, a x < t ∧ t < b y :=
    fun w => rectangle_iff.mp (inside w.val w.property)
  obtain ⟨price, hprice⟩ := Classical.skolem.mp pick
  refine ⟨domains.attach.image price, ?_, Finset.card_image_le.trans Finset.card_attach.le⟩
  intro x y he
  obtain ⟨w, hw, hx, hy⟩ := cover x y he
  let i : domains := ⟨w, hw⟩
  exact ⟨price i, Finset.mem_image_of_mem price (Finset.mem_attach domains i),
    hprice i x hx y hy⟩

/-- An exact rectangle cover of a graph with a nonempty interval on each
edge gives an upper bound on the number of prices needed. -/
theorem price_bound_of_exact
    (cover : ∀ x y, edge x y ↔ ∃ w ∈ domains, x ∈ A w ∧ y ∈ B w)
    (forced : ∀ x y, edge x y → a x < b y) :
    ∃ S : Finset ℝ, Hits edge a b S ∧ S.card ≤ domains.card :=
  list_of_cover (fun x y => (cover x y).mp)
    (fun w hw x hx y hy => forced x y ((cover x y).mpr ⟨w, hw, hx, hy⟩))

/-- The price budget is feasible exactly when the graph is covered by at
most that many rectangles inside the threshold relation. Empty rectangles
allow padding. The equivalence includes budget zero and the empty graph. -/
theorem budget_iff [Fintype X] [Fintype Y] (n : ℕ) :
    (∃ S : Finset ℝ, Hits edge a b S ∧ S.card ≤ n) ↔
      ∃ (L : Fin n → Finset X) (R : Fin n → Finset Y),
        (∀ x y, edge x y → ∃ i, x ∈ L i ∧ y ∈ R i) ∧
        (∀ i, ∀ x ∈ L i, ∀ y ∈ R i, a x < b y) := by
  classical
  constructor
  · rintro ⟨S, hS, hcard⟩
    let e : S ↪ Fin n := S.equivFin.toEmbedding.trans (Fin.castLEEmb hcard)
    let L (i : Fin n) := Finset.univ.filter (fun x => ∃ t : S, e t = i ∧ a x < t.val)
    let R (i : Fin n) := Finset.univ.filter (fun y => ∃ t : S, e t = i ∧ t.val < b y)
    refine ⟨L, R, ?_, ?_⟩
    · intro x y he
      obtain ⟨t, ht, h₁, h₂⟩ := hS x y he
      let v : S := ⟨t, ht⟩
      exact ⟨e v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl, h₁⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl, h₂⟩⟩
    · intro i x hx y hy
      obtain ⟨s, hs, h₁⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨t, ht, h₂⟩ := (Finset.mem_filter.mp hy).2
      have hst := e.injective (hs.trans ht.symm)
      rw [hst] at h₁
      exact h₁.trans h₂
  · rintro ⟨L, R, cover, inside⟩
    have hc : ∀ x y, edge x y → ∃ i ∈ Finset.univ, x ∈ L i ∧ y ∈ R i := by
      intro x y he
      obtain ⟨i, hi⟩ := cover x y he
      exact ⟨i, Finset.mem_univ i, hi⟩
    simpa only [Finset.card_univ, Fintype.card_fin] using
      list_of_cover hc (fun i _ => inside i)

end LatticeStagePrices.Threshold
