import PercolationIR.StarLimit

/-! # Strengthened first-edge bound with a prescribed finite neighbourhood

Once the box contains the whole neighbourhood of `x`, the inclusion of its
vertices into the ambient graph identifies the two stars. This preserves the
local degree in the coefficient and fixes the finite index set on the right
throughout the rest of the exhaustion.
-/

open Filter Topology SimpleGraph MeasureTheory
open scoped Classical

namespace PercolationIR.SeedStarDefect
open FirstEdgeFinite BoxExhaustion

variable {V : Type*}

/-- The finite-box inequality expressed using ambient vertices and bits. -/
theorem box_star (G : SimpleGraph V) (p : unitInterval) {x t : V} (hne : x ≠ t)
    (N : Finset V) (hN : ∀ y, y ∈ N ↔ G.Adj x y)
    (S : Set V) [Fintype S] [DecidableEq S] (hx : x ∈ S) (ht : t ∈ S) (hs : ↑N ⊆ S) :
    (1 + ((N.card : ℝ) - 1) * (p : ℝ) ^ 2) * (law (Sym2 V) p).real (boxEvent G S x t) ≤
      (p : ℝ) * ∑ y ∈ N, (law (Sym2 V) p).real (boxEvent G S y t) := by
  let a : S := ⟨x, hx⟩
  let b : S := ⟨t, ht⟩
  let D := (G.induce S).neighborFinset a
  have hab : a ≠ b := fun h => hne (congrArg Subtype.val h)
  have hmem (u : S) : u ∈ D ↔ u.val ∈ N := by
    rw [hN]
    exact (G.induce S).mem_neighborFinset a u
  have hmap : ∀ u ∈ D, u.val ∈ N := fun u hu => (hmem u).mp hu
  have hinj : ∀ u ∈ D, ∀ v ∈ D, u.val = v.val → u = v :=
    fun _ _ _ _ he => Subtype.ext he
  have hsur : ∀ y ∈ N, ∃ u, ∃ _ : u ∈ D, u.val = y :=
    fun y hy => ⟨⟨y, hs hy⟩, (hmem _).mpr hy, rfl⟩
  have hdeg : (G.induce S).degree a = N.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_bij (fun u _ => u.val) hmap hinj hsur
  have h := star_finite (G.induce S) p.property.1 p.property.2 hab hdeg
  rw [tau_induce_eq] at h
  refine h.trans_eq (congrArg ((p : ℝ) * ·) ?_)
  exact Finset.sum_bij (fun u _ => u.val) hmap hinj hsur
    (fun u _ => tau_induce_eq G p S u b)

/-- The full product-law star bound on any countable graph. Only the root
needs a finite neighbourhood. The degree used is its actual degree in `G`,
including when incident bonds have been removed. -/
theorem fullTau_star [Countable V] (G : SimpleGraph V) (p : unitInterval) {x t : V}
    (hne : x ≠ t) (N : Finset V) (hN : ∀ y, y ∈ N ↔ G.Adj x y) :
    (1 + ((N.card : ℝ) - 1) * (p : ℝ) ^ 2) * fullTau G p x t ≤
      (p : ℝ) * ∑ y ∈ N, fullTau G p y t := by
  let K : Set.FiniteExhaustion (Set.univ : Set V) := Set.countable_univ.finiteExhaustion
  have hroot := (box_convergence G p K x t).2
  have hsum := tendsto_finsetSum N fun y _ => (box_convergence G p K y t).2
  refine le_of_tendsto_of_tendsto (hroot.const_mul (1 + ((N.card : ℝ) - 1) * (p : ℝ) ^ 2))
    (hsum.const_mul (p : ℝ)) ?_
  filter_upwards [eventually_inside K ((N.finite_toSet.insert t).insert x)] with n hn
  let := Fintype.ofFinite (K n)
  exact box_star G p hne N hN (K n) (hn (Or.inl rfl)) (hn (Or.inr (Or.inl rfl)))
    (fun _ hy => hn (Or.inr (Or.inr hy)))

end PercolationIR.SeedStarDefect
