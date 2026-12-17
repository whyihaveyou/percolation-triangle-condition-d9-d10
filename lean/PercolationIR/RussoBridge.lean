import PercolationIR.FiniteRusso
import PercolationIR.PivotalBridge

/-! Directed exits in the closed-state Russo identity. Each undirected edge
has two possible orientations. Their contributions have disjoint supports. -/
noncomputable section
open scoped Classical
open SimpleGraph
namespace PercolationIR.RussoBridge
open FirstEdgeFinite FiniteRusso PivotalBridge
variable {V : Type*} [DecidableEq V] [Fintype V]

def arcs (G : SimpleGraph V) : Finset (V × V) :=
  Finset.univ.filter fun ab => G.Adj ab.1 ab.2

omit [DecidableEq V] in
theorem mem_arcs (G : SimpleGraph V) (ab : V × V) : ab ∈ arcs G ↔ G.Adj ab.1 ab.2 := by
  simp [arcs]

/-- Replace a sum over bonds by a sum over ordered adjacent pairs. -/
theorem sum_over_arcs (G : SimpleGraph V) (f : Sym2 V → ℝ) (g : V × V → ℝ)
    (h : ∀ a b, G.Adj a b → f s(a,b) = g (a,b) + g (b,a)) :
    ∑ e ∈ G.edgeFinset, f e = ∑ ab ∈ arcs G, g ab := by
  have hm : ∀ ab ∈ arcs G, s(ab.1, ab.2) ∈ G.edgeFinset := fun ab hab =>
    mem_edgeFinset.mpr (G.mem_edgeSet.mpr ((mem_arcs G ab).mp hab))
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ab : V × V => s(ab.1, ab.2)) hm g]
  refine Finset.sum_congr rfl fun e => ?_
  induction e using Sym2.inductionOn with
  | _ a b =>
    intro he
    have hab : G.Adj a b := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
    have eq : ((arcs G).filter fun ab => s(ab.1,ab.2) = s(a,b)) = {(a,b), (b,a)} := by
      ext ⟨u,v⟩
      simp only [Finset.mem_filter, mem_arcs, Sym2.eq_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨And.right, fun hv => ⟨?_, hv⟩⟩
      rcases hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hab
      · exact hab.symm
    rw [eq, Finset.sum_pair (show (a,b) ≠ (b,a) from fun hh => hab.ne (congrArg Prod.fst hh))]
    exact h a b hab

theorem gain_probability {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) (p : ℝ) (r t : V) :
    prob p (fun ω => ¬ conn G r t ω ∧ conn G r t (forceOpen s(a,b) ω)) =
      prob p (oriented G r t a b) + prob p (oriented G r t b a) := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have eq : (¬ conn G r t ω ∧ conn G r t (forceOpen s(a,b) ω)) ↔
      oriented G r t a b ω ∨ oriented G r t b a ω :=
    and_comm.trans (gain_iff_oriented hab r t ω)
  simp only [eq]
  by_cases h : oriented G r t a b ω
  · simp [h, oriented_disjoint h]
  · simp [h]

/-- Two-point derivative summed over oriented exits in the original sample. -/
theorem two_point (G : SimpleGraph V) (p : ℝ) (r t : V) :
    (1-p) * deriv (fun q => tau G q r t) p =
      ∑ ab ∈ arcs G, prob p (oriented G r t ab.1 ab.2) := by
  rw [russo_closed_tau]
  exact sum_over_arcs G _ _ fun _ _ hab => gain_probability hab p r t

/-- The endpoint is retained for the resampling of the exterior. -/
theorem susceptibility_directed (G : SimpleGraph V) (p : ℝ) (r : V) :
    (1-p) * deriv (fun q => ∑ t, tau G q r t) p =
      ∑ ab ∈ arcs G, ∑ t, prob p (oriented G r t ab.1 ab.2) := by
  rw [russo_closed_sum_tau_events]
  refine sum_over_arcs G _ _ fun a b hab => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => gain_probability hab p r t

/-- The alternative form weights each outward edge by the full volume of the
component on the other side, before opening that edge. -/
theorem susceptibility_exit_volume (G : SimpleGraph V) (p : ℝ) (r : V) :
    (1-p) * deriv (fun q => ∑ t, tau G q r t) p =
      ∑ ab ∈ arcs G, expect p (fun ω => (exitSize G r ab.1 ab.2 ω : ℝ)) := by
  rw [susceptibility_directed]
  exact Finset.sum_congr rfl fun ab _ => sum_prob_oriented G p r ab.1 ab.2

end PercolationIR.RussoBridge
