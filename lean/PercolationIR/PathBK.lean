import PercolationIR.DeletionPaths
import PercolationIR.ActiveLaw
import PercolationIR.DisjointPaths

/-! Two-arm and three-terminal estimates for the actual infinite-volume
Bernoulli law. The proof works throughout the range `0 ≤ p ≤ 1/2`. -/
noncomputable section
open Set SimpleGraph MeasureTheory
open scoped Classical
namespace PercolationIR.PathBK
open FirstEdgeFinite BoxExhaustion BernoulliCluster KernelLimit LatticeApplication
open FiniteBK ActiveLaw DisjointPaths DeletionPaths DeletionLattice
variable {V : Type*} {d : ℕ}

def flags {E : Type*} (U : Set E) : Config E := fun e => decide (e ∈ U)

theorem flags_true {E : Type*} {U : Set E} {e : E} : flags U e = true ↔ e ∈ U := by
  simp [flags]

def link (G : SimpleGraph V) (x y : V) (U : Set (Sym2 V)) : Prop :=
  conn G x y (flags U)

theorem increasing_link (G : SimpleGraph V) (x y : V) : Increasing (link G x y) := by
  intro u v h hu
  have hl : openGraph G (flags u) ≤ openGraph G (flags v) := by
    intro a b hab
    exact ⟨hab.1,flags_true.mpr (h (flags_true.mp hab.2))⟩
  exact Reachable.mono hl hu

theorem link_of_witness {G : SimpleGraph V} {x y : V} {ω : Config (Sym2 V)}
    {A : Finset (Sym2 V)} (h : Witness G x y ω A) : link G x y (A : Set _) :=
  by unfold link; apply h.2; exact fun _ he => flags_true.mpr he

theorem certified_link (G : SimpleGraph V) (x y : V) : certified (link G x y) = event G x y := by
  ext ω
  constructor
  · rintro ⟨A,ha,h⟩
    have hl : openGraph G (flags (A : Set _)) ≤ openGraph G ω := by
      intro a b hab
      exact ⟨hab.1,ha _ (flags_true.mp hab.2)⟩
    exact Reachable.mono hl h
  · rintro ⟨w⟩
    have h := walk_witness w
    exact ⟨_,fun e he => (h.1 e he).2,link_of_witness h⟩

theorem two_arm (p : unitInterval) (hp : (p:ℝ) ≤ 1/2) : TwoArm d p := by
  intro u y x
  have h := bk p hp (increasing_link (lattice d) u y) (increasing_link (lattice d) y x)
  rw [certified_link,certified_link] at h
  rw [realKernel_eq, ← fullTau_eq_kernel lattice_adj p u y, ← fullTau_eq_kernel lattice_adj p y x]
  refine (measureReal_mono ?_).trans h
  rintro ω ⟨w,hw,hy⟩
  obtain ⟨A,B,ha,hb,hab⟩ := split_witnesses hw hy
  refine ⟨A ∪ B, ?_, A, B, Finset.coe_subset.mpr Finset.subset_union_left,
    Finset.coe_subset.mpr Finset.subset_union_right, Finset.disjoint_coe.mpr hab,
    link_of_witness ha,link_of_witness hb⟩
  intro e he
  rcases Finset.mem_union.mp he with h1 | h2
  · exact (ha.1 e h1).2
  · exact (hb.1 e h2).2

theorem tree (p : unitInterval) (hp : (p:ℝ) ≤ 1/2) (ht : Summable (realKernel d p)) :
    Tree d p := by
  intro b y
  let L := link (lattice d)
  let C := fun z => certified (DisjointOccurThree (L 0 z) (L b z) (L y z))
  have cover : joint b y ⊆ ⋃ z, C z := by
    rintro ω ⟨hb,hy⟩
    obtain ⟨z,A,B,D,ha,hb',hd,hab,had,hbd⟩ := branch_witnesses
      (show conn (lattice d) 0 b ω from hb) (show conn (lattice d) 0 y ω from hy)
    refine Set.mem_iUnion.mpr ⟨z,A ∪ B ∪ D, ?_, A,B,D, ?_, ?_, ?_,
      Finset.disjoint_coe.mpr hab, Finset.disjoint_coe.mpr had, Finset.disjoint_coe.mpr hbd,
      link_of_witness ha, link_of_witness hb',link_of_witness hd⟩
    · intro e he
      simp only [Finset.mem_union] at he
      rcases he with (he|he)|he
      · exact (ha.1 e he).2
      · exact (hb'.1 e he).2
      · exact (hd.1 e he).2
    · exact Finset.coe_subset.mpr (Finset.subset_union_left.trans Finset.subset_union_left)
    · exact Finset.coe_subset.mpr (Finset.subset_union_right.trans Finset.subset_union_left)
    · exact Finset.coe_subset.mpr Finset.subset_union_right
  have hn := realKernel_nonneg d p
  have hu (x : Site d) : realKernel d p x ≤ 1 := by
    rw [realKernel_eq]
    exact measureReal_le_one
  refine union_bound cover (ht.of_nonneg_of_le (fun z => mul_nonneg
    (mul_nonneg (hn z) (hn (b-z))) (hn (y-z))) ?_) ?_
  · intro z
    exact (mul_le_of_le_one_right (mul_nonneg (hn _) (hn _)) (hu _)).trans
      (mul_le_of_le_one_right (hn _) (hu _))
  · intro z
    have h := bk_three p hp (increasing_link (lattice d) 0 z)
      (increasing_link (lattice d) b z) (increasing_link (lattice d) y z)
    rw [certified_link,certified_link,certified_link] at h
    rw [realKernel_eq, ← fullTau_eq_kernel lattice_adj p b z, ← fullTau_eq_kernel lattice_adj p y z]
    exact h

/-- The five-leg pointwise estimate has no remaining path or BK hypothesis. -/
theorem pointwise_lattice (p : unitInterval) (hp : (p:ℝ) ≤ 1/2) (ht : Summable (realKernel d p)) :
    PointwiseBound d p := pointwise p ht (two_arm p hp) (tree p hp ht)

end PercolationIR.PathBK
