import PercolationIR.FirstEdgeFinite
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Russo's formula for finite Bernoulli bond percolation

The observable is fixed as the common Bernoulli parameter varies. Every
real observable on the finite configuration space is bounded. The expectation
is a polynomial in the real parameter. Differentiating the product before
pairing configurations avoids division by `p` or `1 - p` and includes the
endpoints. The graph formulas sum over unordered edges exactly once.
-/

noncomputable section
open scoped Classical
open SimpleGraph
namespace PercolationIR.FiniteRusso
open FirstEdgeFinite

section Bits
variable {E : Type*} [DecidableEq E]

/-- Assign a prescribed value to a single bond. -/
def force (e : E) (b : Bool) (ω : Config E) : Config E := Function.update ω e b

abbrev forceOpen (e : E) := force e true
abbrev forceClosed (e : E) := force e false

@[simp] theorem force_same (e : E) (b : Bool) (ω : Config E) : force e b ω e = b :=
  Function.update_self _ _ _

theorem force_other {i e : E} (hi : i ≠ e) (b : Bool) (ω : Config E) :
    force e b ω i = ω i := Function.update_of_ne hi _ _

theorem force_of_eq {e : E} {b : Bool} {ω : Config E} (h : ω e = b) : force e b ω = ω := by
  rw [← h]
  exact Function.update_eq_self _ _

theorem force_flip (e : E) (b : Bool) (ω : Config E) : force e b (flip e ω) = force e b ω := by
  funext i
  by_cases hi : i = e
  · subst i
    rw [force_same, force_same]
  · rw [force_other hi, force_other hi, flip_other hi]

/-- Difference between the two completions of the same outside configuration. -/
def edgeDiff (e : E) (F : Config E → ℝ) (ω : Config E) : ℝ :=
  F (forceOpen e ω) - F (forceClosed e ω)

/-- Gain from opening an edge, counted only in closed configurations. -/
def closedGain (e : E) (F : Config E → ℝ) (ω : Config E) : ℝ :=
  if ω e = false then F (forceOpen e ω) - F ω else 0

theorem edgeDiff_flip (e : E) (F : Config E → ℝ) (ω : Config E) :
    edgeDiff e F (flip e ω) = edgeDiff e F ω := by
  unfold edgeDiff forceOpen forceClosed
  rw [force_flip, force_flip]

theorem closedGain_eq (e : E) (F : Config E → ℝ) (ω : Config E) :
    closedGain e F ω = F (forceOpen e ω) - F ω := by
  cases h : ω e <;> simp [closedGain, h, forceOpen, force_of_eq h]

theorem closedGain_eq_ite (e : E) (F : Config E → ℝ) (ω : Config E) :
    closedGain e F ω = if ω e = false then edgeDiff e F ω else 0 := by
  cases h : ω e <;> simp [closedGain, h, edgeDiff, forceClosed, force_of_eq h]

variable [Fintype E]

/-- Finite product expectation with exactly the weights of `FirstEdgeFinite.prob`. -/
def expect (p : ℝ) (F : Config E → ℝ) : ℝ := ∑ ω, mass p ω * F ω

theorem expect_indicator (p : ℝ) (A : Config E → Prop) :
    expect p (fun ω => if A ω then 1 else 0) = prob p A := by
  simp only [expect, prob, mul_ite, mul_one, mul_zero]

theorem expect_sum {ι : Type*} (p : ℝ) (s : Finset ι) (F : ι → Config E → ℝ) :
    expect p (fun ω => ∑ i ∈ s, F i ω) = ∑ i ∈ s, expect p (F i) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The differentiated factor is `1` on an open bit and `-1` on a closed bit. -/
theorem hasDerivAt_mass (p : ℝ) (ω : Config E) :
    HasDerivAt (fun q => mass q ω)
      (∑ e, rest p e ω * (if ω e then 1 else -1)) p := by
  have h (e : E) : HasDerivAt (fun q : ℝ => factor q (ω e))
      (if ω e then 1 else (-1 : ℝ)) p := by
    cases he : ω e
    · simpa [factor] using (hasDerivAt_id' p).const_sub 1
    · simpa [factor] using hasDerivAt_id' p
  exact HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun e q => factor q (ω e))
    (f' := fun e => if ω e then 1 else (-1 : ℝ)) (fun e _ => h e)

private theorem sum_by_flip (e : E) (f g : Config E → ℝ)
    (h : ∀ ω, f ω + f (flip e ω) = g ω + g (flip e ω)) : (∑ ω, f ω) = ∑ ω, g ω := by
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun ω _ => h ω)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, (flip e).sum_comp f,
    (flip e).sum_comp g] at hs
  linarith only [hs]

/-- Pair the two configurations differing at `e`. The differentiated weights
have opposite signs and the two undifferentiated weights add to `rest`. -/
theorem derivative_term_eq (p : ℝ) (e : E) (F : Config E → ℝ) :
    (∑ ω, rest p e ω * (if ω e then 1 else -1) * F ω) = expect p (edgeDiff e F) := by
  unfold expect
  apply sum_by_flip e
  intro ω
  rw [mass_split p e ω, mass_split p e (flip e ω), rest_flip, edgeDiff_flip, flip_same]
  have hop : force e (!(ω e)) ω = flip e ω := by
    rw [← force_flip e _ ω]
    exact force_of_eq (flip_same e ω)
  unfold edgeDiff forceOpen forceClosed
  cases h : ω e <;> rw [h] at hop <;> simp only [Bool.not_false, Bool.not_true] at hop <;>
    simp [factor, hop, force_of_eq h] <;> ring

/-- Finite Russo formula for an arbitrary fixed real observable. -/
theorem hasDerivAt_expect (p : ℝ) (F : Config E → ℝ) :
    HasDerivAt (fun q => expect q F) (∑ e, expect p (edgeDiff e F)) p := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun ω q => mass q ω * F ω)
    (A' := fun ω => (∑ e, rest p e ω * (if ω e then 1 else -1)) * F ω)
    (fun ω _ => (hasDerivAt_mass p ω).mul_const (F ω))
  simp only [Finset.sum_mul] at hd
  rw [Finset.sum_comm] at hd
  simp only [derivative_term_eq] at hd
  exact hd

theorem russo (p : ℝ) (F : Config E → ℝ) :
    deriv (fun q => expect q F) p = ∑ e, expect p (edgeDiff e F) :=
  (hasDerivAt_expect p F).deriv

/-- The difference is invariant under the flip. Restricting its expectation
to closed states therefore supplies the factor `1 - p` for each edge. -/
theorem expect_closedGain (p : ℝ) (e : E) (F : Config E → ℝ) :
    (1 - p) * expect p (edgeDiff e F) = expect p (closedGain e F) := by
  unfold expect
  rw [Finset.mul_sum]
  apply sum_by_flip e
  intro ω
  rw [mass_split p e ω, mass_split p e (flip e ω), rest_flip, closedGain_eq_ite,
    closedGain_eq_ite, edgeDiff_flip, flip_same]
  cases h : ω e <;> simp [factor] <;> ring

/-- Closed-state Russo identity without a division by `1 - p`. -/
theorem russo_closed (p : ℝ) (F : Config E → ℝ) :
    (1 - p) * deriv (fun q => expect q F) p = ∑ e, expect p (closedGain e F) := by
  rw [russo, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => expect_closedGain p e F

/-- Move the sum inside the expectation and enumerate the actual closed bits. -/
theorem russo_closed_sum (p : ℝ) (F : Config E → ℝ) :
    (1 - p) * deriv (fun q => expect q F) p =
      expect p (fun ω => ∑ e ∈ Finset.univ with ω e = false, (F (forceOpen e ω) - F ω)) := by
  rw [russo_closed, ← expect_sum p Finset.univ (fun e => closedGain e F)]
  apply congrArg (expect p)
  funext ω
  rw [Finset.sum_filter]
  rfl

end Bits

section Graph
variable {V : Type*} [DecidableEq V]

/-- Changing a missing edge or a loop has no effect on the random open graph. -/
theorem openGraph_force_of_notMem (G : SimpleGraph V) {e : Sym2 V} (he : e ∉ G.edgeSet)
    (b : Bool) (ω : Config (Sym2 V)) : openGraph G (force e b ω) = openGraph G ω := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  change (G.Adj x y ∧ force e b ω s(x,y) = true) ↔ (G.Adj x y ∧ ω s(x,y) = true)
  refine and_congr_right fun hxy => ?_
  have hne : s(x,y) ≠ e := fun h => he (h ▸ G.mem_edgeSet.mpr hxy)
  rw [force_other hne]

/-- The only possible change after opening `e` is the addition of that edge. -/
theorem openGraph_le_forceOpen (G : SimpleGraph V) (e : Sym2 V) (ω : Config (Sym2 V)) :
    openGraph G ω ≤ openGraph G (forceOpen e ω) := by
  intro a b hab
  refine ⟨hab.1, ?_⟩
  by_cases h : s(a,b) = e
  · rw [h, forceOpen, force_same]
  · rw [forceOpen, force_other h]
    exact hab.2

/-- A pivotal bond for a fixed connection, independent of the tested bit. -/
def pivotal (G : SimpleGraph V) (x t : V) (e : Sym2 V) (ω : Config (Sym2 V)) : Prop :=
  conn G x t (forceOpen e ω) ∧ ¬ conn G x t (forceClosed e ω)

/-- In a closed configuration, the forced-closed graph is the current graph. -/
theorem closed_pivotal_iff (G : SimpleGraph V) (x t : V) (e : Sym2 V) (ω : Config (Sym2 V)) :
    (ω e = false ∧ pivotal G x t e ω) ↔
      (¬ conn G x t ω ∧ conn G x t (forceOpen e ω)) := by
  unfold pivotal forceOpen forceClosed
  cases h : ω e <;> simp [force_of_eq h, and_comm]

private theorem edgeDiff_conn (G : SimpleGraph V) (x t : V) (e : Sym2 V) (ω : Config (Sym2 V)) :
    edgeDiff e (fun v => if conn G x t v then 1 else 0) ω =
      if pivotal G x t e ω then 1 else 0 := by
  have hm : conn G x t (forceClosed e ω) → conn G x t (forceOpen e ω) := by
    have h := openGraph_le_forceOpen G e (forceClosed e ω)
    unfold forceOpen forceClosed force at h
    rw [Function.update_idem] at h
    exact fun ht => Reachable.mono h ht
  by_cases hc : conn G x t (forceClosed e ω)
  · simp [edgeDiff, pivotal, hc, hm hc]
  · simp [edgeDiff, pivotal, hc]

variable [Fintype V]

/-- For a function of the open graph, only actual unordered edges contribute. -/
theorem hasDerivAt_graph (G : SimpleGraph V) (p : ℝ) (F : SimpleGraph V → ℝ) :
    HasDerivAt (fun q => expect q (fun ω => F (openGraph G ω)))
      (∑ e ∈ G.edgeFinset, expect p (edgeDiff e (fun ω => F (openGraph G ω)))) p := by
  rw [Finset.sum_subset (Finset.subset_univ G.edgeFinset)]
  · exact hasDerivAt_expect p _
  · intro e _ he
    have h : e ∉ G.edgeSet := fun h => he (mem_edgeFinset.mpr h)
    simp only [expect, edgeDiff, forceOpen, forceClosed, openGraph_force_of_notMem G h,
      sub_self, mul_zero, Finset.sum_const_zero]

/-- Closed-state formula with the edge sum outside the expectation. -/
theorem russo_graph_closed (G : SimpleGraph V) (p : ℝ) (F : SimpleGraph V → ℝ) :
    (1 - p) * deriv (fun q => expect q (fun ω => F (openGraph G ω))) p =
      ∑ e ∈ G.edgeFinset, expect p (closedGain e (fun ω => F (openGraph G ω))) := by
  rw [(hasDerivAt_graph G p F).deriv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => expect_closedGain p e _

/-- Configuration-wise version for subsequent exploration of the root cluster. -/
theorem russo_graph_closed_sum (G : SimpleGraph V) (p : ℝ) (F : SimpleGraph V → ℝ) :
    (1 - p) * deriv (fun q => expect q (fun ω => F (openGraph G ω))) p =
      expect p (fun ω => ∑ e ∈ G.edgeFinset with ω e = false,
        (F (openGraph G (forceOpen e ω)) - F (openGraph G ω))) := by
  rw [russo_graph_closed, ← expect_sum p G.edgeFinset
    (fun e => closedGain e (fun ω => F (openGraph G ω)))]
  apply congrArg (expect p)
  funext ω
  rw [Finset.sum_filter]
  rfl

/-- Russo's formula for `FirstEdgeFinite.tau`, counting each pivotal edge once. -/
theorem hasDerivAt_tau (G : SimpleGraph V) (p : ℝ) (x t : V) :
    HasDerivAt (fun q => tau G q x t) (∑ e ∈ G.edgeFinset, prob p (pivotal G x t e)) p := by
  let F (ω : Config (Sym2 V)) : ℝ := if conn G x t ω then 1 else 0
  have hd : HasDerivAt (fun q => expect q F) (∑ e ∈ G.edgeFinset, expect p (edgeDiff e F)) p :=
    hasDerivAt_graph G p (fun H => if H.Reachable x t then 1 else 0)
  have hf : (fun q => expect q F) = (fun q => tau G q x t) :=
    funext fun q => expect_indicator q (conn G x t)
  have he (e : Sym2 V) : expect p (edgeDiff e F) = prob p (pivotal G x t e) := by
    rw [show edgeDiff e F = (fun ω => if pivotal G x t e ω then 1 else 0) from
      funext (edgeDiff_conn G x t e)]
    exact expect_indicator p _
  simp only [hf, he] at hd
  exact hd

/-- Closed-state version written as connection events in the current graph
and the graph after opening `e`. The event itself forces the bit to be closed. -/
theorem russo_closed_tau (G : SimpleGraph V) (p : ℝ) (x t : V) :
    (1 - p) * deriv (fun q => tau G q x t) p = ∑ e ∈ G.edgeFinset,
      prob p (fun ω => ¬ conn G x t ω ∧ conn G x t (forceOpen e ω)) := by
  rw [(hasDerivAt_tau G p x t).deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  let F (ω : Config (Sym2 V)) : ℝ := if conn G x t ω then 1 else 0
  have hf : edgeDiff e F = (fun ω => if pivotal G x t e ω then 1 else 0) :=
    funext (edgeDiff_conn G x t e)
  rw [← expect_indicator p (pivotal G x t e), ← hf, expect_closedGain, ← expect_indicator]
  apply congrArg (expect p)
  funext ω
  rw [closedGain_eq_ite, hf, ← closed_pivotal_iff]
  by_cases he : ω e = false <;> simp [he]

/-- Number of vertices in the component of `x`, including `x` itself. -/
def clusterVolume (x : V) (H : SimpleGraph V) : ℝ :=
  ((Finset.univ.filter (fun y => H.Reachable x y)).card : ℝ)

omit [DecidableEq V] in
theorem clusterVolume_eq_sum (x : V) (H : SimpleGraph V) :
    clusterVolume x H = ∑ y : V, if H.Reachable x y then (1 : ℝ) else 0 := by
  unfold clusterVolume
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun y _ => by split <;> simp

/-- The susceptibility is the expectation of the actual finite root volume. -/
theorem expect_clusterVolume (G : SimpleGraph V) (p : ℝ) (x : V) :
    expect p (fun ω => clusterVolume x (openGraph G ω)) = ∑ t, tau G p x t := by
  simp only [clusterVolume_eq_sum]
  rw [expect_sum p Finset.univ (fun t ω => if (openGraph G ω).Reachable x t then 1 else 0)]
  exact Finset.sum_congr rfl fun t _ => expect_indicator p (conn G x t)

/-- Finite-volume susceptibility derivative as the sum of forced differences. -/
theorem hasDerivAt_sum_tau (G : SimpleGraph V) (p : ℝ) (x : V) :
    HasDerivAt (fun q => ∑ t, tau G q x t)
      (∑ e ∈ G.edgeFinset, expect p (edgeDiff e (fun ω => clusterVolume x (openGraph G ω)))) p := by
  simp_rw [← expect_clusterVolume]
  exact hasDerivAt_graph G p (clusterVolume x)

/-- Closed-edge susceptibility identity, with the random sum ready to group
by the cluster of `x` in the original configuration. -/
theorem russo_closed_sum_tau (G : SimpleGraph V) (p : ℝ) (x : V) :
    (1 - p) * deriv (fun q => ∑ t, tau G q x t) p =
      expect p (fun ω => ∑ e ∈ G.edgeFinset with ω e = false,
        (clusterVolume x (openGraph G (forceOpen e ω)) - clusterVolume x (openGraph G ω))) := by
  simp_rw [← expect_clusterVolume]
  exact russo_graph_closed_sum G p (clusterVolume x)

/-- The same derivative with the endpoint exposed for a cluster-deletion argument. -/
theorem russo_closed_sum_tau_events (G : SimpleGraph V) (p : ℝ) (x : V) :
    (1 - p) * deriv (fun q => ∑ t, tau G q x t) p =
      ∑ e ∈ G.edgeFinset, ∑ t, prob p (fun ω => ¬ conn G x t ω ∧ conn G x t (forceOpen e ω)) := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (A := fun t q => tau G q x t)
    (A' := fun t => deriv (fun q => tau G q x t) p)
    (fun t _ => (hasDerivAt_tau G p x t).differentiableAt.hasDerivAt)
  rw [hd.deriv, Finset.mul_sum, Finset.sum_comm (s := G.edgeFinset)]
  exact Finset.sum_congr rfl fun t _ => russo_closed_tau G p x t

/-- Existence form for the finite step of the deletion identity. Each summand
records a formerly disconnected vertex reached by opening a single bond. -/
theorem finite_russo_identity (G : SimpleGraph V) (p : ℝ) (x : V) :
    ∃ a : ℝ, HasDerivAt (fun q => ∑ t, tau G q x t) a p ∧
      (1 - p) * a = ∑ e ∈ G.edgeFinset, ∑ t,
        prob p (fun ω => ¬ conn G x t ω ∧ conn G x t (forceOpen e ω)) :=
  ⟨_, (hasDerivAt_sum_tau G p x).differentiableAt.hasDerivAt,
    russo_closed_sum_tau_events G p x⟩

end Graph
end PercolationIR.FiniteRusso
