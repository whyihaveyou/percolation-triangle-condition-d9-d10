import PercolationIR.TiltScalar
import PercolationIR.TiltCount

/-! Entropy of the whole cluster exploration in a finite graph. The ratio
uses only the graph edges touching the cluster. Every single edge is
independent of whether at least one of its endpoints is reached. -/
noncomputable section
open SimpleGraph
open scoped Classical
namespace PercolationIR.TiltFinite
open FirstEdgeFinite FiniteRusso PivotalBridge ClusterResampling TiltMass TiltCount TiltScalar
variable {V : Type*} [Fintype V] {p q : ℝ}

private theorem factor_pos (hp : 0 < p) (hp' : p < 1) (b : Bool) : 0 < factor p b := by
  cases b
  · exact sub_pos.mpr hp'
  · exact hp

theorem weight_pos (G : SimpleGraph V) (r : V)
    (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) (ω : Config (Sym2 V)) :
    0 < weight G r p q ω :=
  Finset.prod_pos fun _ _ => div_pos (factor_pos hq hq' _) (factor_pos hp hp' _)

theorem log_weight (G : SimpleGraph V) (r : V)
    (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) (ω : Config (Sym2 V)) :
    -Real.log (weight G r p q ω) = ∑ e ∈ G.edgeFinset,
      if e ∈ touching (cluster G r ω) then Real.log (factor p (ω e) / factor q (ω e)) else 0 := by
  unfold weight
  rw [Real.log_prod (fun e _ => (div_pos (factor_pos hq hq' (ω e)) (factor_pos hp hp' _)).ne'),
    ← Finset.sum_neg_distrib, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Real.log_inv, inv_div]

variable [DecidableEq V]

theorem entropy (G : SimpleGraph V) (r : V) (hp : 0 < p) (hp' : p < 1)
    (hq : 0 < q) (hq' : q < 1) :
    expect p (fun ω => -Real.log (weight G r p q ω)) =
      expect p (fun ω => ((revealed G r ω).card : ℝ)) * cost p q := by
  simp_rw [log_weight G r hp hp' hq hq']
  rw [expect_sum p G.edgeFinset (fun e ω => if e ∈ touching (cluster G r ω) then
    Real.log (factor p (ω e) / factor q (ω e)) else 0),
    expect_card_revealed_eq_sum_prob, Finset.sum_mul]
  exact Finset.sum_congr rfl fun e _ => bit (q := q) _ e (prob_open_and_touching G p r e)

/-- Change parameter on an arbitrary root-cluster event. -/
theorem compare (G : SimpleGraph V) (r : V) {D : ℕ}
    (hD : ∀ x, (G.neighborFinset x).card ≤ D) (hp : 0 < p) (hp' : p < 1)
    (hq : 0 < q) (hq' : q < 1) (A : Finset V → Prop) :
    prob q (fun ω => A (cluster G r ω)) ≤ 2 * prob p (fun ω => A (cluster G r ω)) +
      2 * ((q-p)^2 / (q*(1-q))) * D * ∑ t, tau G p r t := by
  have hn := prob_cluster_tilt G r hp hp' hq hq' (fun _ => True)
  simp only [ite_true, prob_univ] at hn
  rw [prob_cluster_tilt G r hp hp' hq hq' A]
  refine (TiltScalar.change hp.le hp'.le _ (weight_pos G r hp hp' hq hq') hn.symm _).trans ?_
  rw [entropy G r hp hp' hq hq']
  apply add_le_add le_rfl
  have nn : 0 ≤ expect p (fun ω => ((revealed G r ω).card : ℝ)) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (mass_nonneg hp.le hp'.le ω) (Nat.cast_nonneg _)
  have hc := mul_le_mul_of_nonneg_left (cost_le hp hp' hq hq') nn
  have hz := mul_le_mul_of_nonneg_right (expect_card_revealed_le G r hD hp.le hp'.le)
    (div_nonneg (sq_nonneg (q-p)) (mul_pos hq (sub_pos.mpr hq')).le)
  exact (mul_le_mul_of_nonneg_left (hc.trans hz) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end PercolationIR.TiltFinite
