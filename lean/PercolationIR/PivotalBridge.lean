import PercolationIR.FirstEdgeFinite

/-! # A single pivotal bond in finite Bernoulli percolation

`Function.update ω s(a,b) bit` forces the bit of the *unordered* pair.
`oriented G r t a b` is evaluated in a single configuration. It already
implies that the edge is closed when `G.Adj a b`. The two orientations are
disjoint, including when a root or a target is an endpoint.
-/

noncomputable section
open scoped Classical
open SimpleGraph
namespace PercolationIR.PivotalBridge
open FirstEdgeFinite

variable {V : Type*} {G : SimpleGraph V} {r t a b : V} {ω : Config (Sym2 V)}

/-- Root side, target side and separation in the same configuration. -/
def oriented (G : SimpleGraph V) (r t a b : V) (ω : Config (Sym2 V)) : Prop :=
  conn G r a ω ∧ conn G b t ω ∧ ¬ conn G r t ω

theorem oriented_disjoint (h : oriented G r t a b ω) : ¬ oriented G r t b a ω :=
  fun h' => h.2.2 (Reachable.trans h.1 h'.2.1)

theorem oriented_outside (h : oriented G r t a b ω) : ¬ conn G r b ω :=
  fun hb => h.2.2 (Reachable.trans hb h.2.1)

/-- Once the exit `a → b` is fixed, its possible targets are precisely the
vertices in the component of `b`. -/
theorem oriented_iff_exit : oriented G r t a b ω ↔
    (conn G r a ω ∧ ¬ conn G r b ω) ∧ conn G b t ω := by
  constructor
  · exact fun h => ⟨⟨h.1, oriented_outside h⟩, h.2.1⟩
  · rintro ⟨⟨ha, hb⟩, ht⟩
    exact ⟨ha, ht, fun hrt => hb (Reachable.trans hrt (Reachable.symm ht))⟩

theorem oriented_closed (hab : G.Adj a b) (h : oriented G r t a b ω) : ω s(a,b) = false := by
  cases he : ω s(a,b) with
  | false => rfl
  | true =>
    have ho : (openGraph G ω).Adj a b := ⟨hab, he⟩
    exact (oriented_outside h (Reachable.trans h.1 ho.reachable)).elim

/-- A walk after adding one bond either stays in the old component or
reaches the other component across that bond. Induction over the last step
also handles walks which cross the bond repeatedly. -/
theorem reachable_one_edge {H J : SimpleGraph V} (hle : H ≤ J) (hab : J.Adj a b)
    (hnew : ∀ ⦃u v⦄, J.Adj u v → H.Adj u v ∨ s(u,v) = s(a,b)) (r t : V) :
    J.Reachable r t ↔ H.Reachable r t ∨
      (H.Reachable r a ∧ H.Reachable b t) ∨ (H.Reachable r b ∧ H.Reachable a t) := by
  constructor
  · intro h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact .inl .rfl
    | tail _ huv ih =>
      rcases hnew huv with hold | he
      · rcases ih with h | ⟨ha, ht⟩ | ⟨hb, ht⟩
        · exact .inl (h.trans hold.reachable)
        · exact .inr (.inl ⟨ha, ht.trans hold.reachable⟩)
        · exact .inr (.inr ⟨hb, ht.trans hold.reachable⟩)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with ha | ⟨ha, _⟩ | ⟨hb, _⟩
          · exact .inr (.inl ⟨ha, .rfl⟩)
          · exact .inr (.inl ⟨ha, .rfl⟩)
          · exact .inl hb
        · rcases ih with hb | ⟨ha, _⟩ | ⟨hb, _⟩
          · exact .inr (.inr ⟨hb, .rfl⟩)
          · exact .inl ha
          · exact .inr (.inr ⟨hb, .rfl⟩)
  · rintro (h | ⟨ha, ht⟩ | ⟨hb, ht⟩)
    · exact h.mono hle
    · exact (ha.mono hle).trans (hab.reachable.trans (ht.mono hle))
    · exact (hb.mono hle).trans (hab.symm.reachable.trans (ht.mono hle))

variable [DecidableEq V]

/-- Forcing a bit closed is exactly deterministic edge deletion. -/
theorem force_false_eq_delete (G : SimpleGraph V) (e : Sym2 V) (ω : Config (Sym2 V)) :
    openGraph G (Function.update ω e false) = openGraph (G.deleteEdges {e}) ω := by
  apply SimpleGraph.ext
  funext u v
  apply propext
  by_cases h : s(u,v) = e <;> simp [openGraph, deleteEdges_adj, h]

/-- Non-edges (including loops) contribute zero to a bit difference. -/
theorem nonedge_inert (hab : ¬ G.Adj a b) (r t : V) (ω : Config (Sym2 V)) :
    conn G r t (Function.update ω s(a,b) true) ↔ conn G r t (Function.update ω s(a,b) false) := by
  have h : openGraph G (Function.update ω s(a,b) true) =
      openGraph G (Function.update ω s(a,b) false) := by
    apply SimpleGraph.ext
    funext u v
    apply propext
    by_cases he : s(u,v) = s(a,b)
    · have hn : ¬ G.Adj u v := by
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact fun huv => hab huv.symm
      simp only [openGraph, hn, false_and]
    · simp only [openGraph, Function.update_of_ne he]
  rw [conn, conn, h]

/-- Exact reachability after forcing an edge open, starting from *any*
configuration. If it was already open, the extra terms are redundant. -/
theorem conn_force_open (hab : G.Adj a b) (r t : V) (ω : Config (Sym2 V)) :
    conn G r t (Function.update ω s(a,b) true) ↔ conn G r t ω ∨
      (conn G r a ω ∧ conn G b t ω) ∨ (conn G r b ω ∧ conn G a t ω) := by
  have hle : openGraph G ω ≤ openGraph G (Function.update ω s(a,b) true) := by
    intro u v h
    refine ⟨h.1, ?_⟩
    by_cases he : s(u,v) = s(a,b)
    · rw [he, Function.update_self]
    · rw [Function.update_of_ne he]
      exact h.2
  have ho : (openGraph G (Function.update ω s(a,b) true)).Adj a b :=
    ⟨hab, Function.update_self ..⟩
  refine reachable_one_edge hle ho ?_ r t
  intro u v h
  by_cases he : s(u,v) = s(a,b)
  · exact .inr he
  · exact .inl ⟨h.1, by rw [← Function.update_of_ne he true ω]; exact h.2⟩

/-- In the original sample, gaining a connection by opening a bond is the
disjoint union of the two directed bridge events. -/
theorem gain_iff_oriented (hab : G.Adj a b) (r t : V) (ω : Config (Sym2 V)) :
    (conn G r t (Function.update ω s(a,b) true) ∧ ¬ conn G r t ω) ↔
      oriented G r t a b ω ∨ oriented G r t b a ω := by
  rw [conn_force_open hab]
  constructor
  · rintro ⟨h, hn⟩
    rcases h with h | ⟨ha, ht⟩ | ⟨hb, ht⟩
    · exact (hn h).elim
    · exact .inl ⟨ha, ht, hn⟩
    · exact .inr ⟨hb, ht, hn⟩
  · rintro (⟨ha, ht, hn⟩ | ⟨hb, ht, hn⟩)
    · exact ⟨.inr (.inl ⟨ha, ht⟩), hn⟩
    · exact ⟨.inr (.inr ⟨hb, ht⟩), hn⟩

/-- Pivotality compares the two forced states and does not depend on the
original value of the tested bit. All three tests on the right are closed-state tests. -/
theorem pivotal_iff_oriented (hab : G.Adj a b) (r t : V) (ω : Config (Sym2 V)) :
    (conn G r t (Function.update ω s(a,b) true) ∧
      ¬ conn G r t (Function.update ω s(a,b) false)) ↔
      oriented G r t a b (Function.update ω s(a,b) false) ∨
      oriented G r t b a (Function.update ω s(a,b) false) := by
  simpa only [Function.update_idem] using
    gain_iff_oriented hab r t (Function.update ω s(a,b) false)

/-- Weighted pointwise difference. Taking `w = 1` gives indicators, and
`w = mass p ω` gives the individual terms in the finite probability sums. -/
theorem indicator_diff (hab : G.Adj a b) (r t : V) (ω : Config (Sym2 V)) (w : ℝ) :
    (if conn G r t (Function.update ω s(a,b) true) then w else 0) -
      (if conn G r t (Function.update ω s(a,b) false) then w else 0) =
    (if oriented G r t a b (Function.update ω s(a,b) false) then w else 0) +
      (if oriented G r t b a (Function.update ω s(a,b) false) then w else 0) := by
  let η := Function.update ω s(a,b) false
  have hpiv := pivotal_iff_oriented hab r t ω
  by_cases hc : conn G r t η
  · have ho := (conn_force_open hab r t η).mpr (.inl hc)
    simp only [η, Function.update_idem] at ho
    have hn : ¬ oriented G r t a b η := fun h => h.2.2 hc
    have hn' : ¬ oriented G r t b a η := fun h => h.2.2 hc
    simp only [η] at hc hn hn'
    simp [ho, hc, hn, hn']
  · by_cases ho : conn G r t (Function.update ω s(a,b) true)
    · rcases hpiv.mp ⟨ho, hc⟩ with h | h
      · simp only [η] at hc
        simp [ho, hc, h, oriented_disjoint h]
      · simp only [η] at hc
        simp [ho, hc, h, oriented_disjoint h]
    · have hn : ¬ oriented G r t a b η := fun h => ho (hpiv.mpr (.inl h)).1
      have hn' : ¬ oriented G r t b a η := fun h => ho (hpiv.mpr (.inr h)).1
      simp only [η] at hc hn hn'
      simp [ho, hc, hn, hn']

section Probability
variable [Fintype V]

/-- Exact finite two-point probability difference with the tested edge
forced open and closed. There is no bound or overlap correction here. -/
theorem prob_diff (hab : G.Adj a b) (p : ℝ) (r t : V) :
    prob p (fun ω => conn G r t (Function.update ω s(a,b) true)) -
      prob p (fun ω => conn G r t (Function.update ω s(a,b) false)) =
    prob p (fun ω => oriented G r t a b (Function.update ω s(a,b) false)) +
      prob p (fun ω => oriented G r t b a (Function.update ω s(a,b) false)) := by
  unfold prob
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => indicator_diff hab r t ω (mass p ω)

/-- An event supported on closed configurations has probability `(1-p)`
times that of its forced-closed version. This also holds when `p = 1`. -/
theorem prob_of_closed {E : Type*} [Fintype E] [DecidableEq E] (p : ℝ) (e : E)
    (A : Config E → Prop) (hA : ∀ ω, A ω → ω e = false) :
    prob p A = (1 - p) * prob p (fun ω => A (Function.update ω e false)) := by
  let B (ω : Config E) := A (Function.update ω e false)
  have hinv (ω : Config E) : B (flip e ω) ↔ B ω := by
    have h : Function.update (flip e ω) e false = Function.update ω e false := by
      funext i
      by_cases hi : i = e
      · subst i
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi, flip_other hi]
    unfold B
    rw [h]
  have hsum : prob p B = prob p (fun ω => ω e = true ∧ B ω) + prob p A := by
    unfold prob
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases hω : ω e with
    | false =>
      have h : Function.update ω e false = ω := by rw [← hω, Function.update_eq_self]
      simp [B, hω, h]
    | true =>
      have h : ¬ A ω := fun ha => Bool.false_ne_true ((hA ω ha).symm.trans hω)
      simp [hω, h]
  rw [prob_open_and p e B hinv] at hsum
  change prob p A = (1 - p) * prob p B
  linarith only [hsum]

/-- Closed-pivotal form of one summand of the finite Russo identity.
The right side is under the original product law, with neither conditioning
nor forced bits. Each directed event entails closure of its bond. -/
theorem closed_pivotal_diff (hab : G.Adj a b) (p : ℝ) (r t : V) :
    (1 - p) * (prob p (fun ω => conn G r t (Function.update ω s(a,b) true)) -
      prob p (fun ω => conn G r t (Function.update ω s(a,b) false))) =
      prob p (oriented G r t a b) + prob p (oriented G r t b a) := by
  rw [prob_diff hab, mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (prob_of_closed p s(a,b) _ fun _ h => oriented_closed hab h).symm
  · exact (prob_of_closed p s(a,b) _ fun _ h => by
      rw [Sym2.eq_swap]
      exact oriented_closed hab.symm h).symm

end Probability

section Clusters
variable [Fintype V]

/-- The actual vertex set reachable in the sampled open graph. -/
def cluster (G : SimpleGraph V) (r : V) (ω : Config (Sym2 V)) : Finset V :=
  Finset.univ.filter (fun t => conn G r t ω)

omit [DecidableEq V] in
@[simp] theorem mem_cluster : t ∈ cluster G r ω ↔ conn G r t ω := by simp [cluster]

omit [DecidableEq V] in
theorem cluster_disjoint (hb : ¬ conn G r b ω) : Disjoint (cluster G r ω) (cluster G b ω) := by
  refine Finset.disjoint_left.mpr fun t hrt hbt => ?_
  exact hb (Reachable.trans (mem_cluster.mp hrt) (Reachable.symm (mem_cluster.mp hbt)))

/-- When the root reaches `a`, opening `ab` attaches precisely the old
component of `b`. The union formula also covers an already internal edge. -/
theorem cluster_force_open_union (hab : G.Adj a b) (ha : conn G r a ω) :
    cluster G r (Function.update ω s(a,b) true) = cluster G r ω ∪ cluster G b ω := by
  ext t
  rw [Finset.mem_union, mem_cluster, mem_cluster, mem_cluster, conn_force_open hab]
  constructor
  · rintro (ht | ⟨_, ht⟩ | ⟨_, ht⟩)
    · exact .inl ht
    · exact .inr ht
    · exact .inl (Reachable.trans ha ht)
  · rintro (ht | ht)
    · exact .inl ht
    · exact .inr (.inl ⟨ha, ht⟩)

/-- No change if both endpoints are inside, or both are outside. -/
theorem cluster_force_open_same (hab : G.Adj a b) (h : conn G r a ω ↔ conn G r b ω) :
    cluster G r (Function.update ω s(a,b) true) = cluster G r ω := by
  ext t
  rw [mem_cluster, mem_cluster, conn_force_open hab]
  constructor
  · rintro (ht | ⟨ha, ht⟩ | ⟨hb, ht⟩)
    · exact ht
    · exact Reachable.trans (h.mp ha) ht
    · exact Reachable.trans (h.mpr hb) ht
  · exact .inl

/-- A directed exit forces closure of the bond. The enlarged root cluster
is a disjoint union, so the integer cardinalities add without truncation. -/
theorem cluster_card_add (hab : G.Adj a b) (ha : conn G r a ω) (hb : ¬ conn G r b ω) :
    (cluster G r (Function.update ω s(a,b) true)).card =
      (cluster G r ω).card + (cluster G b ω).card := by
  rw [cluster_force_open_union hab ha, Finset.card_union_of_disjoint (cluster_disjoint hb)]

/-- On a directed bridge the exact gain equals the other component size. -/
theorem cluster_gain_of_oriented (hab : G.Adj a b) (h : oriented G r t a b ω) :
    (cluster G r (Function.update ω s(a,b) true)).card - (cluster G r ω).card =
      (cluster G b ω).card := by
  rw [cluster_card_add hab h.1 (oriented_outside h), Nat.add_sub_cancel_left]

/-- Contribution of `a → b`, zero unless it leaves the root cluster. -/
def exitSize (G : SimpleGraph V) (r a b : V) (ω : Config (Sym2 V)) : ℕ :=
  if conn G r a ω ∧ ¬ conn G r b ω then (cluster G b ω).card else 0

/-- All cases in one formula. At most one contribution is nonzero. -/
theorem cluster_card_force_open (hab : G.Adj a b) (r : V) (ω : Config (Sym2 V)) :
    (cluster G r (Function.update ω s(a,b) true)).card =
      (cluster G r ω).card + (exitSize G r a b ω + exitSize G r b a ω) := by
  by_cases ha : conn G r a ω <;> by_cases hb : conn G r b ω
  · rw [cluster_force_open_same hab (iff_of_true ha hb)]
    simp [exitSize, ha, hb]
  · rw [cluster_card_add hab ha hb]
    simp [exitSize, ha, hb]
  · rw [Sym2.eq_swap, cluster_card_add hab.symm hb ha]
    simp [exitSize, ha, hb]
  · rw [cluster_force_open_same hab (iff_of_false ha hb)]
    simp [exitSize, ha, hb]

/-- The two forced configurations differ in root-cluster volume by the
exit contributions computed entirely in the forced-closed configuration. -/
theorem cluster_card_diff (hab : G.Adj a b) (r : V) (ω : Config (Sym2 V)) :
    (cluster G r (Function.update ω s(a,b) true)).card -
      (cluster G r (Function.update ω s(a,b) false)).card =
    exitSize G r a b (Function.update ω s(a,b) false) +
      exitSize G r b a (Function.update ω s(a,b) false) := by
  have h := cluster_card_force_open hab r (Function.update ω s(a,b) false)
  rw [Function.update_idem] at h
  rw [h, Nat.add_sub_cancel_left]

omit [DecidableEq V] in
/-- Sum over all possible targets of one directed exit. -/
theorem sum_oriented (G : SimpleGraph V) (r a b : V) (ω : Config (Sym2 V)) :
    (∑ t, if oriented G r t a b ω then (1 : ℝ) else 0) = (exitSize G r a b ω : ℝ) := by
  by_cases h : conn G r a ω ∧ ¬ conn G r b ω
  · rw [exitSize, ite_eq_left h, cluster, ← Finset.sum_boole]
    exact Finset.sum_congr rfl fun t _ => by simp [oriented_iff_exit, h]
  · simp [oriented_iff_exit, h, exitSize]

/-- The total probability over targets is the expectation of the size of
the component across this directed exit, counted only when there is an exit. -/
theorem sum_prob_oriented (G : SimpleGraph V) (p : ℝ) (r a b : V) :
    (∑ t, prob p (oriented G r t a b)) =
      ∑ ω, mass p ω * (exitSize G r a b ω : ℝ) := by
  unfold prob
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← sum_oriented, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by simp [mul_ite]

/-- One undirected bond's contribution to the closed-state Russo sum for
susceptibility. The expectation on the right uses the original product law. -/
theorem sum_closed_pivotal_diff (hab : G.Adj a b) (p : ℝ) (r : V) :
    (1 - p) * (∑ t, (prob p (fun ω => conn G r t (Function.update ω s(a,b) true)) -
      prob p (fun ω => conn G r t (Function.update ω s(a,b) false)))) =
      ∑ ω, mass p ω * ((exitSize G r a b ω : ℝ) + (exitSize G r b a ω : ℝ)) := by
  rw [Finset.mul_sum]
  simp only [closed_pivotal_diff hab, Finset.sum_add_distrib, sum_prob_oriented, mul_add]

end Clusters
end PercolationIR.PivotalBridge
