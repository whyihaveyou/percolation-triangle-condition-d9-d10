import PercolationIR.PathBK

/-! Susceptibility after isolating one site. Reflection exchanges the two
sites. Only the unrestricted kernel is assumed summable. -/
noncomputable section
open SimpleGraph MeasureTheory Set
open scoped Classical
namespace PercolationIR.SeedSymmetry
open BoxExhaustion LatticeApplication KernelLimit
variable {d : ℕ}

def puncture (v : Site d) := (lattice d).deleteIncidenceSet v

theorem puncture_eq (v : Site d) : puncture v = (lattice d).deleteEdges {e | v ∈ e} := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  simp only [puncture,deleteIncidenceSet_adj,deleteEdges_adj,Set.mem_ofPred_eq,Sym2.mem_iff]
  tauto

theorem reflect_adj (w v : Site d) {a b : Site d} (hab : (puncture v).Adj a b) :
    (puncture (w-v)).Adj (w-a) (w-b) := by
  obtain ⟨h,ha,hb⟩ := deleteIncidenceSet_adj.mp hab
  refine deleteIncidenceSet_adj.mpr ⟨?_, sub_right_inj.ne.mpr ha, sub_right_inj.ne.mpr hb⟩
  rw [lattice_adj, show w-b-(w-a) = a-b by abel]
  exact (lattice_adj _ _).mp h.symm

theorem reflect_tau (p : unitInterval) (w v a b : Site d) :
    fullTau (puncture v) p a b = fullTau (puncture (w-v)) p (w-a) (w-b) := by
  have hl (u x y : Site d) := fullTau_le_of_injective (H := puncture u) (J := puncture (w-u))
    p (fun t => w-t) (Equiv.subLeft w).injective (fun _ _ => reflect_adj w u) x y
  exact (hl v a b).antisymm (by simpa only [sub_sub_cancel] using hl (w-v) (w-a) (w-b))

theorem reflect_sum (p : unitInterval) (e : Site d) :
    (∑' x, fullTau (puncture e) p 0 x) = ∑' x, fullTau (puncture 0) p e x := by
  rw [← (Equiv.subLeft e).tsum_eq (fullTau (puncture 0) p e)]
  refine tsum_congr fun x => ?_
  change fullTau (puncture e) p 0 x = fullTau (puncture 0) p e (e-x)
  simpa only [sub_self,sub_zero] using reflect_tau p e e 0 x

theorem full_sum (p : unitInterval) (ht : Summable (realKernel d p)) (u : Site d) :
    Summable (fullTau (lattice d) p u) ∧
    ∑' x, fullTau (lattice d) p u x = susceptibility d p := by
  have he : fullTau (lattice d) p u = realKernel d p ∘ (Equiv.subLeft u) := by
    funext x
    rw [realKernel_eq]
    exact fullTau_eq_kernel lattice_adj _ _ _
  rw [he]
  exact ⟨(Equiv.subLeft u).summable_iff.mpr ht, (Equiv.subLeft u).tsum_eq _⟩

theorem dominated (p : unitInterval) (v u x : Site d) :
    fullTau (puncture v) p u x ≤ fullTau (lattice d) p u x :=
  fullTau_le_of_injective (H := puncture v) (J := lattice d) p id Function.injective_id
    (fun _ _ h => (deleteIncidenceSet_adj.mp h).1) u x

theorem punctured_sum (p : unitInterval) (ht : Summable (realKernel d p)) (v u : Site d) :
    Summable (fullTau (puncture v) p u) ∧
    ∑' x, fullTau (puncture v) p u x ≤ susceptibility d p := by
  obtain ⟨hf,he⟩ := full_sum p ht u
  have h := hf.of_nonneg_of_le (fun _ => measureReal_nonneg) (dominated p v u)
  exact ⟨h,(h.tsum_le_tsum (dominated p v u) hf).trans_eq he⟩

theorem row_bound (p : unitInterval) (ht : Summable (realKernel d p)) (e : Site d)
    (h : ∀ x, fullTau (lattice d) p e x ≤ fullTau (puncture 0) p e x +
      fullTau (lattice d) p e 0 * fullTau (puncture e) p 0 x) :
    susceptibility d p / (1 + realKernel d p e) ≤ ∑' x, fullTau (puncture 0) p e x := by
  obtain ⟨hf,he⟩ := full_sum p ht e
  have h1 := (punctured_sum p ht 0 e).1
  have h2 := (punctured_sum p ht e 0).1.mul_left (fullTau (lattice d) p e 0)
  have h3 := hf.tsum_le_tsum h (h1.add h2)
  rw [he, h1.tsum_add h2,tsum_mul_left,reflect_sum,fullTau_comm (lattice d) p e 0] at h3
  refine (div_le_iff₀ (add_pos_of_pos_of_nonneg one_pos (realKernel_nonneg d p e))).mpr ?_
  rw [realKernel_eq,mul_add,mul_one, mul_comm _ (kernel _ _ _)]
  exact h3

end PercolationIR.SeedSymmetry
