import PercolationIR.TiltSecond
import PercolationIR.LatticeSharp
import PercolationIR.TailSqrt

/-! Lower bounds for the critical volume tail from the subcritical second
moment and a matching upper bound on the truncated first moment. -/
noncomputable section
open SimpleGraph MeasureTheory Set Filter Topology
open scoped Classical
namespace PercolationIR.TiltLower
open FirstEdgeFinite BoxExhaustion KernelLimit BernoulliCluster LatticeApplication TiltSecond
variable {d : ℕ} {p q : unitInterval}

theorem tail_mono (hpq : p ≤ q) (k : ℕ) : volumeTail d p k ≤ volumeTail d q k := by
  have hm := measurable_tail d k
  unfold volumeTail volumeTailAt μ
  rw [← (threshold_law _ p).measureReal_preimage hm.nullMeasurableSet,
    ← (threshold_law _ q).measureReal_preimage hm.nullMeasurableSet]
  refine measureReal_mono ?_
  intro u hu
  have h : openGraph (lattice d) (fun e => threshold p (u e)) ≤
      openGraph (lattice d) (fun e => threshold q (u e)) := by
    intro a b hab
    refine ⟨hab.1, ?_⟩
    have hp : u s(a,b) < p := by simpa [threshold] using hab.2
    exact ite_eq_left (hp.trans_le hpq)
  exact le_trans hu (Set.encard_mono (fun _ hy => Reachable.mono h hy))

theorem integral_N (p : unitInterval) (S : Finset (Site d)) :
    (∫ ω, N S ω ∂μ d p) = ∑ x ∈ S, realKernel d p x := by
  unfold N
  have ht (x : Site d) : Integrable ({η | x ∈ cluster d η 0}.indicator (1 : Ω d → ℝ)) (μ d p) :=
    (integrable_const (1:ℝ)).indicator (measurable_mem d 0 x)
  rw [integral_finsetSum S (fun x _ => ht x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_indicator_one (measurable_mem d 0 x),realKernel_eq]
  rfl

def tailInd (d k : ℕ) := {ω : Ω d | ↑k ≤ (cluster d ω 0).encard}.indicator (1 : Ω d → ℝ)

theorem split_N (k : ℕ) (S : Finset (Site d)) (ω : Ω d) :
    N S ω ≤ (∑ j ∈ Finset.range k, tailInd d (j+1) ω) + N S ω * tailInd d k ω := by
  let U := S.filter fun x => x ∈ cluster d ω 0
  have hv : (U.card : ℕ∞) ≤ (cluster d ω 0).encard := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_mono fun _ hx => (Finset.mem_filter.mp hx).2
  have hn (j : ℕ) : 0 ≤ tailInd d j ω := by
    unfold tailInd
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases h : ↑k ≤ (cluster d ω 0).encard
  · have h1 : tailInd d k ω = 1 := by simp [tailInd, indicator, h]
    rw [h1,mul_one]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hn (j+1))
  · have h0 : tailInd d k ω = 0 := by simp [tailInd, indicator, h]
    rw [h0,mul_zero,add_zero,N_eq_card]
    have hl : U.card ≤ k := (ENat.natCast_le_natCast.mp (hv.trans (le_of_not_ge h)))
    have he : ∑ j ∈ Finset.range U.card, tailInd d (j+1) ω = (U.card : ℝ) := by
      refine (Finset.sum_congr rfl (g := fun _ => (1:ℝ)) ?_).trans (by simp)
      intro j hj
      have hj' : ↑(j+1) ≤ (cluster d ω 0).encard :=
        le_trans (ENat.natCast_le_natCast.mpr (Finset.mem_range.mp hj)) hv
      simp only [Nat.cast_add, Nat.cast_one] at hj'
      simp [tailInd, indicator, hj']
    exact he.symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl)
      (fun j _ _ => hn (j+1)))

theorem split_chi (hp : (p:ℝ) ≤ 1/2) (hs : Summable (realKernel d p)) (hpq : p ≤ q) (k : ℕ) :
    susceptibility d p ≤ (∑ j ∈ Finset.range k, volumeTail d q (j+1)) +
      Real.sqrt (susceptibility d p ^ 3 * volumeTail d q k) := by
  have hi (j : ℕ) : Integrable (tailInd d j) (μ d p) :=
    (integrable_const _).indicator (measurable_tail d j)
  have he (j : ℕ) : (∫ ω, tailInd d j ω ∂μ d p) = volumeTail d p j :=
    integral_indicator_one (measurable_tail d j)
  unfold susceptibility at *
  refine Real.tsum_le_of_sum_le (realKernel_nonneg d p) fun S => ?_
  rw [← integral_N]
  have hpart := integrable_finsetSum (Finset.range k) (fun j _ => hi (j+1))
  have hlarge : Integrable (fun ω => N S ω * tailInd d k ω) (μ d p) := by
    convert (integrable_N p S).indicator (measurable_tail d k) using 1
    ext ω
    by_cases hm : ↑k ≤ (cluster d ω 0).encard <;> simp [tailInd, indicator, hm]
  refine (integral_mono (integrable_N p S) (hpart.add hlarge) (split_N k S)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hpart hlarge, integral_finsetSum _ (fun j _ => hi (j+1))]
  simp only [he]
  refine add_le_add (Finset.sum_le_sum fun j _ => tail_mono hpq (j+1)) ?_
  exact (integral_N_tail_le p hp hs S k).trans (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (tail_mono hpq k) (pow_nonneg (tsum_nonneg (realKernel_nonneg d p)) 3)))

end PercolationIR.TiltLower
