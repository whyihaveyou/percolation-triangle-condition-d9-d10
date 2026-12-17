import PercolationIR.TiltTransfer
import PercolationIR.TiltDensity
import PercolationIR.TiltUpper
import PercolationIR.TiltLower

/-! # From subcritical susceptibility to the volume tail and density

A finite-target second moment controls the part of the susceptibility
above a volume cutoff. The parameter is chosen so that the part below the
cutoff costs at most half of the susceptibility. -/
noncomputable section
open Filter Topology MeasureTheory
namespace PercolationIR.TiltConsequences
open BernoulliCluster LatticeApplication
variable {d : ℕ}

/-- A lower bound for the tail at a cutoff of order the square of the
susceptibility. -/
theorem recover {X S F : ℝ} (hx : 0 < X) (hf : 0 ≤ F)
    (hs : 2*S ≤ X) (h : X ≤ S + Real.sqrt (X^3*F)) : 1/(4*X) ≤ F := by
  have hh : X/2 ≤ Real.sqrt (X^3*F) := by linarith only [hs,h]
  have hh' := (Real.le_sqrt (by positivity) (by positivity)).mp hh
  apply (div_le_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hx)).mp
  linarith only [hh']

/-- A critical upper estimate and the susceptibility bounds yield a matching
lower estimate. The tree bound is used at the smaller parameter only. -/
theorem volume (hc0 : 0 < (critical d : ℝ)) (hc : (critical d : ℝ) ≤ 1/2)
    (hχ : TwoSidedAt (𝓝[>] (0 : ℝ)) (fun t => susceptibility d ((critical d : ℝ) - t))
      (fun t => 1 / t)) :
    TwoSidedAt atTop (volumeTail d (critical d)) (fun k => (Real.sqrt k)⁻¹) := by
  have hc1 : (critical d : ℝ) < 1 := hc.trans_lt (by norm_num)
  obtain ⟨C,hC,hu⟩ := TiltUpper.critical_volumeTail_upper hc0 hc1 hχ TiltTransfer.tails
  have htop : ∀ᶠ k in atTop, volumeTail d (critical d) k ≤ C * (Real.sqrt k)⁻¹ :=
    (eventually_gt_atTop 0).mono hu
  obtain ⟨B,hB,hpre⟩ := volume_prefix_bound hC htop
  obtain ⟨a,b,ha,hb,hcomp⟩ := hχ
  let u := a / (2*B)
  have hu0 : 0 < u := by unfold u; positivity
  let t : ℕ → ℝ := fun k => u * (Real.sqrt k)⁻¹
  have ht : Tendsto t atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hi : Tendsto (fun k : ℕ => Real.sqrt k) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa [t] using (tendsto_const_nhds (x:=u)).mul hi.inv_tendsto_atTop
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
      change 0 < u * (Real.sqrt k)⁻¹
      positivity
  refine ⟨u/(4*b), C, by positivity,hC,?_⟩
  filter_upwards [htop, ht.eventually hcomp, ht.eventually (Ioo_mem_nhdsGT hc0),
    eventually_gt_atTop (0:ℕ)] with k huk hχk htk hk
  refine ⟨?_,huk⟩
  have ht0 : 0 < t k := htk.1
  have hp0 := sub_pos.mpr htk.2
  have hpc := sub_lt_self (critical d : ℝ) ht0
  let p : unitInterval := ⟨_,hp0.le,(hpc.trans hc1).le⟩
  have hs := LatticeSharp.summable (d:=d) (p:=p) hpc
  have hx : 0 < susceptibility d p := (mul_pos ha (one_div_pos.mpr ht0)).trans_le hχk.1
  have hsmall : 2 * (∑ j ∈ Finset.range k, volumeTail d (critical d) (j+1)) ≤
      susceptibility d p := by
    refine (mul_le_mul_of_nonneg_left (hpre k) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    apply le_trans _ hχk.1
    have hk' : 0 < Real.sqrt k := by positivity
    unfold t u
    field_simp
    exact le_rfl
  have hsplit := TiltLower.split_chi (p:=p) (q:=critical d) (hpc.le.trans hc) hs hpc.le k
  have hlarge := recover hx (show 0 ≤ volumeTail d (critical d) k from measureReal_nonneg)
    hsmall hsplit
  refine le_trans ?_ hlarge
  calc
    u/(4*b) * (Real.sqrt k)⁻¹ = 1 / (4 * (b * (1 / t k))) := by
      unfold t
      have hk' : 0 < Real.sqrt k := by positivity
      field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hχk.2 (by norm_num))

/-- The two comparisons for the actual product law, with no input about
critical volume probabilities or supercritical percolation. -/
theorem volume_density (hc0 : 0 < (critical d : ℝ)) (hc : (critical d : ℝ) ≤ 1/2)
    (hχ : TwoSidedAt (𝓝[>] (0 : ℝ)) (fun t => susceptibility d ((critical d : ℝ) - t))
      (fun t => 1 / t)) :
    TwoSidedAt (𝓝[>] (0 : ℝ)) (fun t => thetaReal d ((critical d : ℝ) + t)) (fun t => t) ∧
    TwoSidedAt atTop (volumeTail d (critical d)) (fun k => (Real.sqrt k)⁻¹) :=
  ⟨TiltDensity.density TiltTransfer.tails hc0 (hc.trans_lt (by norm_num)) hχ, volume hc0 hc hχ⟩

end PercolationIR.TiltConsequences
