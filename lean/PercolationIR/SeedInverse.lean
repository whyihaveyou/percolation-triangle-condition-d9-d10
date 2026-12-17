import PercolationIR.SeedLimit
import PercolationIR.SeedDetour

/-! A reciprocal susceptibility estimate on the infinite lattice. The
ordered deleted-star pair sum below is an actual two-point diagram. -/
noncomputable section
open Filter Topology SimpleGraph Set MeasureTheory
open scoped Classical
namespace PercolationIR.SeedInverse
open FirstEdgeFinite BoxExhaustion SeedSymmetry SeedDetour SeedLimit SeedGraphTree
open KernelLimit LatticeApplication
variable {d : ℕ}

def overlap (d : ℕ) (p : unitInterval) : ℝ :=
  ∑ ef ∈ (directions d).offDiag, ∑' z, fullTau (puncture 0) p ef.1 z * fullTau (puncture 0) p ef.2 z

theorem ne_zero {e : Site d} (he : e ∈ directions d) : e ≠ 0 := by
  have h : (lattice d).Adj 0 e := by rwa [lattice_adj, sub_zero]
  exact h.ne.symm

theorem isolated (p : unitInterval) {e : Site d} (he : e ∈ directions d) :
    fullTau (puncture 0) p e 0 = 0 := by
  rw [fullTau_comm]
  have h : event (puncture 0) 0 e = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    obtain ⟨_,ha,_⟩ := (conn_first_edge _ (ne_zero he).symm ω).mp hω
    exact (deleteIncidenceSet_adj.mp ha).2.1 rfl
  rw [fullTau,h,measureReal_empty]

theorem deleted_row (p : unitInterval) (hp : (p:ℝ) ≤ 1/2) (ht : Summable (realKernel d p))
    (i : Fin d) (e : Site d) (he : e ∈ directions d) :
    susceptibility d p / (1 + realKernel d p (axis i)) ≤ ∑' x, fullTau (puncture 0) p e x := by
  have h := row_bound p ht e (fun x => by
    rw [puncture_eq, puncture_eq]
    exact fullTau_detour _ _ hp (ne_zero he) x)
  rw [realKernel_eq, lattice_neighbour p i e he] at h
  rw [realKernel_eq]
  exact h

theorem total_loss (p : unitInterval) (hp : (p:ℝ) ≤ 1/2) (ht : Summable (realKernel d p)) :
    Summable (fun x : Site d => pairLoss p x) ∧
    (∑' x : Site d, pairLoss p x) ≤ susceptibility d p * overlap d p := by
  let f := fun ef : Site d × Site d => fun x =>
    (law (Sym2 (Site d)) p).real (joint (puncture 0) ef.1 ef.2 x)
  have h (ef : Site d × Site d) (_ : ef ∈ (directions d).offDiag) : Summable (f ef) :=
    summable_joint _ _ _ _ (punctured_sum p ht 0 ef.1).1
  refine ⟨summable_sum h, ?_⟩
  unfold pairLoss overlap
  rw [Summable.tsum_finsetSum h, Finset.mul_sum]
  exact Finset.sum_le_sum fun ef _ => tsum_joint_le _ p hp
    (fun z => (punctured_sum p ht 0 z).1) (fun z => (punctured_sum p ht 0 z).2) ef.1 ef.2

theorem star_with_root (p : unitInterval) (x : Site d) :
    (if x = 0 then (1:ℝ) else 0) + (p:ℝ) * (∑ e ∈ directions d, fullTau (puncture 0) p e x) -
      (p:ℝ)^2/2 * pairLoss p x ≤ fullTau (lattice d) p 0 x := by
  by_cases hx : x = 0
  · subst x
    rw [ite_eq_left rfl, Finset.sum_eq_zero (fun _ he => isolated p he), mul_zero,add_zero,fullTau_self]
    exact sub_le_self _ (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => measureReal_nonneg))
  · rw [ite_eq_right hx, zero_add]
    exact lattice_lower p x

theorem seed_lower (p : unitInterval) (hp : (p:ℝ) ≤ 1/2) (ht : Summable (realKernel d p))
    (i : Fin d) :
    1 + (p:ℝ) * ((2*(d:ℝ)) * (susceptibility d p / (1 + realKernel d p (axis i)))) -
      (p:ℝ)^2/2 * (susceptibility d p * overlap d p) ≤ susceptibility d p := by
  have hs (e : Site d) (_ : e ∈ directions d) : Summable (fullTau (puncture 0) p e) :=
    (punctured_sum p ht 0 e).1
  have hr : Summable (fun x : Site d => if x = 0 then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by simp)
  obtain ⟨hl,hb⟩ := total_loss p hp ht
  have h1 := (summable_sum hs).mul_left (p:ℝ)
  have h2 := hl.mul_left ((p:ℝ)^2/2)
  obtain ⟨hf,he⟩ := full_sum p ht 0
  have h := ((hr.add h1).sub h2).tsum_le_tsum (star_with_root p) hf
  rw [he,(hr.add h1).tsum_sub h2,hr.tsum_add h1,tsum_ite_eq,tsum_mul_left,tsum_mul_left,
    Summable.tsum_finsetSum hs] at h
  have h3 := Finset.sum_le_sum (s := directions d) (deleted_row p hp ht i)
  rw [Finset.sum_const,nsmul_eq_mul,card_directions,Nat.cast_mul,Nat.cast_ofNat] at h3
  exact (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 p.property.1))
    (mul_le_mul_of_nonneg_left hb (by positivity))).trans h

theorem positive (p : unitInterval) (ht : Summable (realKernel d p)) :
    0 < susceptibility d p := by
  obtain ⟨hs,he⟩ := full_sum p ht 0
  have h := hs.le_tsum 0 (fun _ _ => measureReal_nonneg)
  rw [he,fullTau_self] at h
  exact one_pos.trans_le h

/-- Equation (cavity) for the actual kernel, with no assumed path bounds. -/
theorem reciprocal (p : unitInterval) (hp : (p:ℝ) ≤ 1/2) (ht : Summable (realKernel d p))
    (i : Fin d) :
    (susceptibility d p)⁻¹ ≤ 1 - 2*(d:ℝ)*(p:ℝ)/(1 + realKernel d p (axis i)) +
      (p:ℝ)^2/2 * overlap d p := by
  rw [← one_div, div_le_iff₀ (positive p ht)]
  have h := seed_lower p hp ht i
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

end PercolationIR.SeedInverse
