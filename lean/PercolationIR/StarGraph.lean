import PercolationIR.FirstEdgeFinite
import PercolationIR.StarBound

/-! # First-edge bound by exposing the complement of a vertex star

`starSet G x t ω` contains the neighbours of `x` connected to `t` with the
entire star deleted. We work with joint probabilities on each fibre, so no
positivity of the fibre mass is required, even at `p = 0` or `p = 1`.
`first_edge_star_improved` applies `PercolationIR.star_scalar` to the
two mixture estimates, with `G.degree x` as the local degree.
-/

noncomputable section
open scoped Classical
open SimpleGraph
namespace PercolationIR.FirstEdgeFinite

section Bits
variable {E : Type*} [Fintype E] [DecidableEq E]

private theorem prob_not_and_sub (p : ℝ) (B A : Config E → Prop) :
    prob p (fun ω => ¬ B ω ∧ A ω) = prob p A - prob p (fun ω => B ω ∧ A ω) := by
  unfold prob
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hb : B ω <;> by_cases ha : A ω <;> simp [hb, ha]

end Bits

section Star
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Neighbours which can reach the target without using any bond at `x`. -/
def starSet (G : SimpleGraph V) (x t : V) (ω : Config (Sym2 V)) : Finset V :=
  (G.neighborFinset x).filter (fun y => conn (G.deleteEdges (G.incidenceSet x)) y t ω)

/-- All star bits are invisible to the grouping variable. -/
theorem starSet_flip (G : SimpleGraph V) (x t : V) {y : V} (hy : y ∈ G.neighborFinset x)
    (ω : Config (Sym2 V)) : starSet G x t (flip s(x,y) ω) = starSet G x t ω := by
  have he : s(x,y) ∈ G.incidenceSet x :=
    G.mk'_mem_incidenceSet_left_iff.mpr ((G.mem_neighborFinset x y).mp hy)
  unfold starSet
  ext z
  rw [Finset.mem_filter, Finset.mem_filter]
  unfold conn
  rw [openGraph_flip_delete G _ he]

/-- Partition any event according to the entire set of surviving neighbours. -/
theorem prob_partition_starSet (G : SimpleGraph V) (p : ℝ) (x t : V)
    (A : Config (Sym2 V) → Prop) :
    prob p A = ∑ S ∈ (G.neighborFinset x).powerset,
      prob p (fun ω => starSet G x t ω = S ∧ A ω) := by
  unfold prob
  rw [Finset.sum_comm (s := (G.neighborFinset x).powerset)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hmem : starSet G x t ω ∈ (G.neighborFinset x).powerset :=
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  rw [Finset.sum_eq_single_of_mem (starSet G x t ω) hmem]
  · simp
  · intro S _ hne
    simp [Ne.symm hne]

omit [DecidableEq V] in
/-- On a fibre, reaching the target is equivalent to one open bit in `S`. -/
private theorem conn_starSet_iff (G : SimpleGraph V) {x t : V} (hne : x ≠ t)
    (S : Finset V) (ω : Config (Sym2 V)) :
    (starSet G x t ω = S ∧ conn G x t ω) ↔
      ((∃ y ∈ S, ω s(x,y) = true) ∧ starSet G x t ω = S) := by
  constructor
  · rintro ⟨rfl, h⟩
    obtain ⟨y, hy, ho, ht⟩ := (conn_first_star G hne ω).mp h
    exact ⟨⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr hy, ht⟩, ho⟩, rfl⟩
  · rintro ⟨⟨y, hy, ho⟩, rfl⟩
    obtain ⟨hadj, ht⟩ := Finset.mem_filter.mp hy
    exact ⟨rfl, (conn_first_star G hne ω).mpr
      ⟨y, (G.mem_neighborFinset x y).mp hadj, ho, ht⟩⟩

omit [Fintype V] in
private theorem starHit_flip {x y : V} {S : Finset V} (hy : y ∉ S)
    (ω : Config (Sym2 V)) :
    (∃ z ∈ S, flip s(x,y) ω s(x,z) = true) ↔ (∃ z ∈ S, ω s(x,z) = true) := by
  refine exists_congr fun z => and_congr_right fun hz => ?_
  have hne : s(x,z) ≠ s(x,y) := fun h => hy ((Sym2.congr_right.mp h) ▸ hz)
  rw [flip_other hne]

/-- Probability that no selected star bit is open, jointly with an event
invariant under the selected flips. The event stays fixed during induction. -/
private theorem prob_no_starHit (p : ℝ) (x : V) (S : Finset V)
    (A : Config (Sym2 V) → Prop) (ha : ∀ y ∈ S, ∀ ω, A (flip s(x,y) ω) ↔ A ω) :
    prob p (fun ω => ¬ (∃ y ∈ S, ω s(x,y) = true) ∧ A ω) =
      (1 - p) ^ S.card * prob p A := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert y S hy ih =>
    let B (ω : Config (Sym2 V)) := ¬ (∃ z ∈ S, ω s(x,z) = true) ∧ A ω
    have hb (ω : Config (Sym2 V)) : B (flip s(x,y) ω) ↔ B ω :=
      and_congr (not_congr (starHit_flip hy ω)) (ha y (Finset.mem_insert_self _ _) ω)
    have hS : prob p B = (1-p) ^ S.card * prob p A :=
      ih (fun z hz => ha z (Finset.mem_insert_of_mem hz))
    have split : (fun ω : Config (Sym2 V) => ¬ (∃ z ∈ insert y S, ω s(x,z) = true) ∧ A ω) =
        (fun ω => ¬ (ω s(x,y) = true) ∧ B ω) := by
      funext ω
      simp only [B, Finset.exists_mem_insert, not_or, and_assoc]
    rw [split, prob_not_and_sub p (fun ω => ω s(x,y) = true) B,
      prob_open_and p _ B hb, hS, Finset.card_insert_of_notMem hy, pow_succ]
    ring

/-- Fibre mass times the probability of at least one open bond to `S`. -/
theorem prob_conn_starSet (G : SimpleGraph V) (p : ℝ) {x t : V} (hne : x ≠ t)
    {S : Finset V} (hS : S ⊆ G.neighborFinset x) :
    prob p (fun ω => starSet G x t ω = S ∧ conn G x t ω) =
      (1 - (1 - p) ^ S.card) * prob p (fun ω => starSet G x t ω = S) := by
  let A (ω : Config (Sym2 V)) := starSet G x t ω = S
  let B (ω : Config (Sym2 V)) := ∃ y ∈ S, ω s(x,y) = true
  have h : (fun ω => starSet G x t ω = S ∧ conn G x t ω) = (fun ω => B ω ∧ A ω) :=
    funext fun ω => propext (conn_starSet_iff G hne S ω)
  have hi (y : V) (hy : y ∈ S) (ω : Config (Sym2 V)) : A (flip s(x,y) ω) ↔ A ω := by
    unfold A
    rw [starSet_flip G x t (hS hy)]
  have hn := prob_no_starHit p x S A hi
  rw [prob_not_and_sub p B A] at hn
  rw [h]
  change prob p (fun ω => B ω ∧ A ω) = (1 - (1 - p) ^ S.card) * prob p A
  linarith only [hn]

/-- If `y ∈ S`, its surviving path also works in the original open graph. -/
theorem prob_neighbor_starSet_of_mem (G : SimpleGraph V) (p : ℝ) (x t : V)
    {S : Finset V} {y : V} (hy : y ∈ S) :
    prob p (fun ω => starSet G x t ω = S ∧ conn G y t ω) =
      prob p (fun ω => starSet G x t ω = S) := by
  apply congrArg (prob p)
  funext ω
  apply propext
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have hmem : y ∈ starSet G x t ω := h.symm ▸ hy
  have ht := (Finset.mem_filter.mp hmem).2
  unfold conn at ht ⊢
  rw [openGraph_delete] at ht
  exact ht.mono (deleteEdges_le _)

/-- On the fibre `S` with `y ∉ S`, the bit `xy` is independent of the
joint event consisting of this fibre and `x` reaching `t`. Opening that
bit then gives a walk from `y` via `x` to `t`. -/
theorem prob_neighbor_starSet_of_notMem (G : SimpleGraph V) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) {x t : V} (hne : x ≠ t)
    {S : Finset V} (hS : S ⊆ G.neighborFinset x) {y : V}
    (hy : y ∈ G.neighborFinset x) (hout : y ∉ S) :
    p * ((1 - (1 - p) ^ S.card) * prob p (fun ω => starSet G x t ω = S)) ≤
      prob p (fun ω => starSet G x t ω = S ∧ conn G y t ω) := by
  let A (ω : Config (Sym2 V)) := starSet G x t ω = S ∧ conn G x t ω
  have hi (ω : Config (Sym2 V)) : A (flip s(x,y) ω) ↔ A ω := by
    unfold A
    rw [conn_starSet_iff G hne S (flip s(x,y) ω), conn_starSet_iff G hne S ω,
      starSet_flip G x t hy, starHit_flip hout]
  rw [← prob_conn_starSet G p hne hS, ← prob_open_and p s(x,y) A hi]
  apply prob_mono hp hp'
  rintro ω ⟨ho, h, ht⟩
  have he : (openGraph G ω).Adj x y := ⟨(G.mem_neighborFinset x y).mp hy, ho⟩
  exact ⟨h, he.symm.reachable.trans ht⟩

/-- Summing the two types of neighbours gives `k + p (n-k) F_k`, times
the fibre mass. The neighbours outside `S` need not be independent. -/
theorem sum_neighbors_starSet (G : SimpleGraph V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {x t : V} (hne : x ≠ t) {S : Finset V} (hS : S ⊆ G.neighborFinset x) :
    ((S.card : ℝ) + p * ((G.degree x : ℝ) - S.card) * (1 - (1 - p) ^ S.card)) *
      prob p (fun ω => starSet G x t ω = S) ≤
        ∑ y ∈ G.neighborFinset x, prob p (fun ω => starSet G x t ω = S ∧ conn G y t ω) := by
  let a := prob p (fun ω => starSet G x t ω = S)
  calc
    _ = (∑ _y ∈ G.neighborFinset x \ S, p * ((1 - (1 - p) ^ S.card) * a)) +
        ∑ _y ∈ S, a := by
      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        Finset.card_sdiff_of_subset hS, Nat.cast_sub (Finset.card_le_card hS),
        G.card_neighborFinset_eq_degree]
      unfold a
      ring
    _ ≤ _ := by
      rw [← Finset.sum_sdiff hS]
      apply add_le_add
      · refine Finset.sum_le_sum fun y hy => ?_
        obtain ⟨hxy, hout⟩ := Finset.mem_sdiff.mp hy
        exact prob_neighbor_starSet_of_notMem G hp hp' hne hS hxy hout
      · exact Finset.sum_le_sum fun _ hy => (prob_neighbor_starSet_of_mem G p x t hy).ge

/-- Exact mixture formula for the two-point function away from the diagonal. -/
theorem tau_eq_sum_starSet (G : SimpleGraph V) (p : ℝ) {x t : V} (hne : x ≠ t) :
    tau G p x t = ∑ S ∈ (G.neighborFinset x).powerset,
      (1 - (1 - p) ^ S.card) * prob p (fun ω => starSet G x t ω = S) := by
  rw [tau, prob_partition_starSet G p x t (conn G x t)]
  exact Finset.sum_congr rfl fun _ hS => prob_conn_starSet G p hne (Finset.mem_powerset.mp hS)

/-- Mixture lower bound for the sum of full-graph neighbour probabilities. -/
theorem starSet_le_sum_tau (G : SimpleGraph V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {x t : V} (hne : x ≠ t) :
    (∑ S ∈ (G.neighborFinset x).powerset,
      ((S.card : ℝ) + p * ((G.degree x : ℝ) - S.card) * (1 - (1 - p) ^ S.card)) *
        prob p (fun ω => starSet G x t ω = S)) ≤ ∑ y ∈ G.neighborFinset x, tau G p y t := by
  calc
    _ ≤ ∑ S ∈ (G.neighborFinset x).powerset, ∑ y ∈ G.neighborFinset x,
        prob p (fun ω => starSet G x t ω = S ∧ conn G y t ω) :=
      Finset.sum_le_sum fun _ hS => sum_neighbors_starSet G hp hp' hne (Finset.mem_powerset.mp hS)
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (prob_partition_starSet G p x t (conn G y t)).symm

/-- The graph comparison with the one-variable inequality supplied separately. -/
theorem first_edge_star_of_scalar (G : SimpleGraph V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {x t : V} (hne : x ≠ t) {n : ℕ} (hdeg : G.degree x = n)
    (hscalar : ∀ k : ℕ, k ≤ n → (1 + ((n : ℝ) - 1) * p ^ 2) * (1 - (1 - p) ^ k) ≤
      p * ((k : ℝ) + p * ((n : ℝ) - k) * (1 - (1 - p) ^ k))) :
    (1 + ((n : ℝ) - 1) * p ^ 2) * tau G p x t ≤
      p * ∑ y ∈ G.neighborFinset x, tau G p y t := by
  subst n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (starSet_le_sum_tau G hp hp' hne) hp)
  rw [tau_eq_sum_starSet G p hne, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun S hS => ?_
  have hk := Finset.card_le_card (Finset.mem_powerset.mp hS)
  rw [G.card_neighborFinset_eq_degree] at hk
  rw [← mul_assoc, ← mul_assoc p (_ + _)]
  exact mul_le_mul_of_nonneg_right (hscalar S.card hk) (prob_nonneg hp hp' _)

/-- Improved first-edge inequality for finite Bernoulli bond percolation.
Only the degree at `x` enters. This also covers an isolated vertex. -/
theorem first_edge_star_improved (G : SimpleGraph V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {x t : V} (hne : x ≠ t) :
    (1 + ((G.degree x : ℝ) - 1) * p ^ 2) * tau G p x t ≤
      p * ∑ y ∈ G.neighborFinset x, tau G p y t :=
  first_edge_star_of_scalar G hp hp' hne rfl (fun k _ => star_scalar hp hp' (G.degree x) k)

end Star
end PercolationIR.FirstEdgeFinite
