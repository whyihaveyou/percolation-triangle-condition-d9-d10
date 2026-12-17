import PercolationIR.OrientedLimit
import PercolationIR.FiniteDeletion
import PercolationIR.DeletionLattice
import Mathlib.Analysis.Normed.Group.Tannery

/-! Embed the finite Russo identity in the ambient lattice. Terms missing
one of the endpoints vanish, so no boundary edge is charged. -/
noncomputable section
open Filter Topology MeasureTheory Set SimpleGraph
open scoped Classical
namespace PercolationIR.BoxDerivative
open BoxExhaustion FirstEdgeFinite FiniteRusso RussoBridge PivotalBridge OrientedLimit
open BernoulliCluster KernelLimit LatticeApplication DeletionLattice
variable {d : ℕ}

def trunc (r : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one r

theorem trunc_val (p : unitInterval) : trunc (p:ℝ) = p := Set.projIcc_val _ _

def piece (S : Set (Site d)) (p : unitInterval) (e : Site d) (bx : Site d × Site d) :=
  (μ d p).real (boxOriented (lattice d) S 0 bx.2 bx.1 (bx.1+e))

def whole (p : unitInterval) (e : Site d) (bx : Site d × Site d) :=
  (μ d p).real (fullOriented (lattice d) 0 bx.2 bx.1 (bx.1+e))

theorem piece_zero (S : Set (Site d)) (p : unitInterval) (e : Site d) (bx : Site d × Site d)
    (h : ¬ (0 ∈ S ∧ bx.2 ∈ S ∧ bx.1 ∈ S ∧ bx.1+e ∈ S)) : piece S p e bx = 0 := by
  rw [piece,boxOriented_eq_empty _ h,measureReal_empty]

/-- Reindex the target and tail into one lattice pair. -/
theorem sum_piece (S : Set (Site d)) [Fintype S] (p : unitInterval) (e : Site d) :
    (∑' bx, piece S p e bx) = ∑ a : S, ∑ t : S, piece S p e (a.val,t.val) := by
  let s := S.toFinset
  have hs : ∀ x, x ∈ s ↔ x ∈ S := fun _ => Set.mem_toFinset
  rw [tsum_eq_sum (s := s ×ˢ s), Finset.sum_product, Finset.sum_subtype s hs]
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_subtype s hs _
  · intro bx h
    exact piece_zero S p e bx fun hh => h (Finset.mem_product.mpr
      ⟨(hs _).mpr hh.2.2.1,(hs _).mpr hh.2.1⟩)

/-- Directed edges of a free box, enumerated by direction and tail. -/
theorem regroup (S : Set (Site d)) [Fintype S] [DecidableEq S] (p : unitInterval)
    (h0 : 0 ∈ S) :
    (∑ ab ∈ arcs ((lattice d).induce S), ∑ t : S, prob p
      (oriented ((lattice d).induce S) ⟨0,h0⟩ t ab.1 ab.2)) =
      ∑ e ∈ directions d, ∑' bx, piece S p e bx := by
  let D := (directions d) ×ˢ (Finset.univ : Finset S)
  let A := D.filter fun ea => ea.2.val + ea.1 ∈ S
  let f := fun ea : Site d × S => ∑ t : S, piece S p ea.1 (ea.2.val,t.val)
  have ha : ∑ ea ∈ A, f ea = ∑ ea ∈ D, f ea := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro ea hD hn
    refine Finset.sum_eq_zero fun t _ => piece_zero S p _ _ ?_
    exact fun h => hn (Finset.mem_filter.mpr ⟨hD,h.2.2.2⟩)
  have hd : (∑ ea ∈ D, f ea) = ∑ e ∈ directions d, ∑' bx, piece S p e bx := by
    simp only [D,Finset.sum_product, f, sum_piece]
  rw [← hd, ← ha]
  refine Finset.sum_bij (fun ab _ => (ab.2.val - ab.1.val,ab.1)) ?_ ?_ ?_ ?_
  · intro ab hab
    have ht : ab.2.val - ab.1.val ∈ directions d := (mem_arcs _ ab).mp hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht,Finset.mem_univ _⟩,
      by simpa only [add_sub_cancel] using (show ab.2.val ∈ S from ab.2.property)⟩
  · rintro ⟨a,b⟩ _ ⟨c,y⟩ _ eq
    obtain ⟨he,rfl⟩ := Prod.mk.inj eq
    exact Prod.ext rfl (Subtype.ext (sub_left_inj.mp he))
  · rintro ⟨e,a⟩ h
    obtain ⟨hd',hb⟩ := Finset.mem_filter.mp h
    have he := (Finset.mem_product.mp hd').1
    refine ⟨(a,⟨a.val+e,hb⟩), (mem_arcs _ _).mpr ?_, ?_⟩
    · change a.val+e-a.val ∈ directions d
      simpa only [add_sub_cancel_left] using he
    · simp
  · rintro ⟨a,b⟩ _
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [prob_oriented_induce_eq]
    change _ = piece S p (b.val - a.val) (a.val,t.val)
    simp only [piece,add_sub_cancel]

def chi (S : Set (Site d)) [Fintype S] [DecidableEq S] (h0 : 0 ∈ S) (r : ℝ) : ℝ :=
  ∑ t : S, tau ((lattice d).induce S) r ⟨0,h0⟩ t

theorem box_deriv (S : Set (Site d)) [Fintype S] [DecidableEq S] (h0 : 0 ∈ S) (p : unitInterval) :
    ∃ a, HasDerivAt (chi S h0) a (p:ℝ) ∧
      (1-(p:ℝ)) * a = ∑ e ∈ directions d, ∑' bx, piece S p e bx := by
  refine ⟨deriv (chi S h0) (p:ℝ),
    (hasDerivAt_sum_tau ((lattice d).induce S) p ⟨0,h0⟩).differentiableAt.hasDerivAt,?_⟩
  exact (susceptibility_directed ((lattice d).induce S) p ⟨0,h0⟩).trans (regroup S p h0)

theorem chi_eq (S : Set (Site d)) [Fintype S] [DecidableEq S] (h0 : 0 ∈ S) (p : unitInterval) :
    chi S h0 p = ∑' x, (μ d p).real (boxEvent (lattice d) S 0 x) := by
  rw [tsum_eq_sum (s := S.toFinset), Finset.sum_subtype S.toFinset (p := (· ∈ S))
    (fun _ => Set.mem_toFinset)]
  · exact Finset.sum_congr rfl fun x _ => tau_induce_eq _ p S ⟨0,h0⟩ x
  · intro x hx
    have he : boxEvent (lattice d) S 0 x = ∅ := Set.eq_empty_of_forall_notMem
      (fun _ hh => hx (Set.mem_toFinset.mpr hh.choose_spec.choose))
    rw [he,measureReal_empty]

theorem zero_mem (d j : ℕ) : (0 : Site d) ∈ cubes d j := by
  intro i
  change -(j:ℤ) ≤ 0 ∧ 0 ≤ (j:ℤ)
  omega

def boxChi (d j : ℕ) : ℝ → ℝ := by
  letI := Fintype.ofFinite (cubes d j)
  exact chi (cubes d j) (zero_mem d j)

theorem boxChi_limit (p : unitInterval) (ht : Summable (realKernel d p)) :
    Tendsto (fun j => boxChi d j p) atTop (𝓝 (susceptibility d p)) := by
  let f := fun j x => (μ d p).real (boxEvent (lattice d) (cubes d j) 0 x)
  have he (j : ℕ) : boxChi d j p = ∑' x, f j x := by
    let := Fintype.ofFinite (cubes d j)
    exact chi_eq (cubes d j) (zero_mem d j) p
  simp only [he,susceptibility]
  refine tendsto_tsum_of_dominated_convergence ht (fun x => ?_) (Eventually.of_forall fun j x => ?_)
  · rw [realKernel_eq]
    exact (box_convergence (lattice d) p (cubes d) 0 x).2
  · rw [Real.norm_of_nonneg (show 0 ≤ f j x from measureReal_nonneg),realKernel_eq]
    exact measureReal_mono (boxEvent_subset _ _ _ _)

end PercolationIR.BoxDerivative
