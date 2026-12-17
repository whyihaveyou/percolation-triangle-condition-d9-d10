import PercolationIR.ClusterResampling

/-! # Change of measure for a finite root cluster

Configurations include bits for every unordered pair. The likelihood ratio
only uses edges of the graph incident to the observed root cluster. -/

noncomputable section
open scoped Classical
open SimpleGraph
namespace PercolationIR.TiltMass
open FirstEdgeFinite PivotalBridge ClusterResampling

variable {V : Type*} [Fintype V]

/-- All graph edges with at least one endpoint in the root cluster. -/
def revealed (G : SimpleGraph V) (r : V) (ω : Config (Sym2 V)) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => e ∈ touching (cluster G r ω)

/-- The likelihood ratio from `p` to `q` on the revealed edges. -/
def weight (G : SimpleGraph V) (r : V) (p q : ℝ) (ω : Config (Sym2 V)) : ℝ :=
  ∏ e ∈ revealed G r ω, factor q (ω e) / factor p (ω e)

theorem mem_revealed {G : SimpleGraph V} {r : V} {ω : Config (Sym2 V)} {e : Sym2 V} :
    e ∈ revealed G r ω ↔ e ∈ G.edgeFinset ∧ e ∈ touching (cluster G r ω) :=
  Finset.mem_filter

@[simp] theorem mem_revealed_pair {G : SimpleGraph V} {r u v : V} {ω : Config (Sym2 V)} :
    s(u,v) ∈ revealed G r ω ↔ G.Adj u v ∧ (u ∈ cluster G r ω ∨ v ∈ cluster G r ω) := by
  rw [mem_revealed, mem_edgeFinset, G.mem_edgeSet, touching_pair]

variable [DecidableEq V]

/-- Resampling every unrevealed bit preserves the cluster. On graph edges
this is exactly `ClusterResampling.mix`, even if the unused bits differ. -/
theorem cluster_piecewise_revealed (G : SimpleGraph V) (r : V) (ω η : Config (Sym2 V)) :
    cluster G r ((revealed G r ω).piecewise ω η) = cluster G r ω := by
  have he : openGraph G ((revealed G r ω).piecewise ω η) =
      openGraph G (mix (cluster G r ω) ω η) := by
    apply SimpleGraph.ext
    funext u v
    by_cases h : G.Adj u v <;> simp [openGraph, Finset.piecewise, mix, h]
  refine Eq.trans ?_ (cluster_mix G r ω η)
  ext t
  rw [mem_cluster, mem_cluster, conn, conn, he]

/-- Exchange all coordinates outside the revealed set of the first copy. -/
private def swapUnrevealed (G : SimpleGraph V) (r : V) (z : Config (Sym2 V) × Config (Sym2 V)) :=
  let S := revealed G r z.1
  (S.piecewise z.1 z.2, S.piecewise z.2 z.1)

private theorem swapUnrevealed_involutive (G : SimpleGraph V) (r : V) :
    Function.Involutive (swapUnrevealed G r) := by
  rintro ⟨ω, η⟩
  have hs : revealed G r ((revealed G r ω).piecewise ω η) = revealed G r ω :=
    congrArg (fun K => G.edgeFinset.filter fun e => e ∈ touching K)
      (cluster_piecewise_revealed G r ω η)
  dsimp only [swapUnrevealed]
  rw [hs]
  simp only [Finset.piecewise_idem_left, Finset.piecewise_idem_right, Finset.piecewise_same]

/-- A product with arbitrary coordinate parameters still has total mass one. -/
private theorem sum_product_mass {E : Type*} [Fintype E] [DecidableEq E] (a : E → ℝ) :
    (∑ η : Config E, ∏ e, factor (a e) (η e)) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : E => Bool) (fun e b => factor (a e) b)]
  simp [factor]

/-- After the swap the second copy uses `p` on revealed edges and `q` elsewhere. -/
private theorem mass_swapUnrevealed (G : SimpleGraph V) (r : V) {p : ℝ} (q : ℝ)
    (hp : 0 < p) (hp' : p < 1) (ω η : Config (Sym2 V)) :
    mass q (swapUnrevealed G r (ω, η)).1 * mass p (swapUnrevealed G r (ω, η)).2 =
      mass p ω * weight G r p q ω *
        ∏ e, factor (if e ∈ revealed G r ω then p else q) (η e) := by
  have hn (b : Bool) : factor p b ≠ 0 := by
    cases b
    · exact (sub_pos.mpr hp').ne'
    · exact hp.ne'
  unfold mass weight
  rw [← Finset.prod_ite_mem_eq (revealed G r ω), ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases h : e ∈ revealed G r ω
  · simp only [swapUnrevealed, Finset.piecewise, ite_eq_left h, mul_div_cancel₀ _ (hn (ω e))]
  · simp only [swapUnrevealed, Finset.piecewise, ite_eq_right h, mul_one]
    exact mul_comm _ _

/-- The finite-sum identity holds for every real `q`. Only the base law
needs strictly positive factors to cancel the denominators in `weight`. -/
theorem prob_cluster_tilt_any_q (G : SimpleGraph V) (r : V) {p : ℝ} (q : ℝ)
    (hp : 0 < p) (hp' : p < 1) (A : Finset V → Prop) :
    prob q (fun ω => A (cluster G r ω)) =
      ∑ ω, if A (cluster G r ω) then mass p ω * weight G r p q ω else 0 := by
  let F (z : Config (Sym2 V) × Config (Sym2 V)) :=
    if A (cluster G r z.1) then mass q z.1 * mass p z.2 else 0
  have total : (∑ η : Config (Sym2 V), mass p η) = 1 :=
    sum_product_mass (fun _ : Sym2 V => p)
  let σ := (swapUnrevealed_involutive G r).toPerm (swapUnrevealed G r)
  calc
    prob q (fun ω => A (cluster G r ω)) = ∑ z, F z := by
      rw [Fintype.sum_prod_type, prob]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : A (cluster G r ω) <;> simp [F, h, ← Finset.mul_sum, total]
    _ = ∑ z, F (swapUnrevealed G r z) := (Equiv.sum_comp σ F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hc (η : Config (Sym2 V)) :
          cluster G r (swapUnrevealed G r (ω, η)).1 = cluster G r ω :=
        cluster_piecewise_revealed G r ω η
      have ht := sum_product_mass (fun e => if e ∈ revealed G r ω then p else q)
      by_cases h : A (cluster G r ω) <;>
        simp [F, hc, h, mass_swapUnrevealed G r q hp hp', ← Finset.mul_sum, ht]

/-- Change of Bernoulli measure for every event of the root cluster. -/
theorem prob_cluster_tilt (G : SimpleGraph V) (r : V) {p q : ℝ}
    (hp : 0 < p) (hp' : p < 1) (_hq : 0 < q) (_hq' : q < 1) (A : Finset V → Prop) :
    prob q (fun ω => A (cluster G r ω)) =
      ∑ ω, if A (cluster G r ω) then mass p ω * weight G r p q ω else 0 :=
  prob_cluster_tilt_any_q G r q hp hp' A

end PercolationIR.TiltMass
