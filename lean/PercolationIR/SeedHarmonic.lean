import PercolationIR.SeedInverse
import PercolationIR.SeedPairs
import PercolationIR.SeedGreenDecay
import PercolationIR.SeedBudget
import PercolationIR.SeedComparison
import PercolationIR.SeedGeometry

/-! Green function upper bounds at p = 1/(2d-1). Both comparisons are
consequences of the star inequality, with the actual local degree after a
deletion. In particular, the input below concerns only a deterministic
square-summable solution of the random walk equation. -/
noncomputable section
open Filter Topology SimpleGraph Set MeasureTheory
open scoped Classical
namespace PercolationIR.SeedHarmonic
open BoxExhaustion SeedSymmetry SeedInverse SeedMaximum SeedComparison SeedGreenDecay
open SeedGeometry SeedBudget SeedBypass KernelLimit LatticeApplication
variable {d : ℕ} {G : Site d → ℝ} {J a L R Z : ℝ}

structure Green (G : Site d → ℝ) (J : ℝ) : Prop where
  square : Summable (fun z => G z ^ 2)
  origin : G 0 = J
  neighbor : ∀ e ∈ directions d, G e = J - 1
  equation : ∀ z, ∑ e ∈ directions d, G (z-e) = (2*d : ℝ)*(G z - if z = 0 then 1 else 0)

/-- An input independent of the Bernoulli probability law. -/
def GreenInput (d : ℕ) (L R Z : ℝ) : Prop :=
  ∃ G : Site d → ℝ, ∃ J, Green G J ∧ L ≤ J ∧ J ≤ R ∧ (∑' z, G z ^ 2) ≤ Z

def barrier (G : Site d → ℝ) (e : Site d) (a c : ℝ) (z : Site d) := c*(G (z-e)-a*G z)

theorem barrier_decay (g : Green G J) (e : Site d) (a c : ℝ) :
    Tendsto (barrier G e a c) cofinite (𝓝 0) := by
  have h := green_decay g.square
  exact cofinite_const_mul c (cofinite_sub_const_mul a
    (h.comp (Equiv.subRight e).injective.tendsto_cofinite) h)

theorem barrier_zero (g : Green G J) {e : Site d} (he : e ∈ directions d) (a c : ℝ) :
    barrier G e a c 0 = c*(J-1-a*J) := by
  have h : (lattice d).Adj 0 e := by rwa [lattice_adj,sub_zero]
  rw [barrier,g.origin,g.neighbor _ ((lattice_adj _ _).mp h.symm)]

theorem barrier_target (g : Green G J) {e : Site d} (he : e ∈ directions d) (a c : ℝ) :
    barrier G e a c e = c*(J-a*(J-1)) := by
  rw [barrier,sub_self,g.origin,g.neighbor e he]

theorem barrier_sum (g : Green G J) {e z : Site d} (hz : z ≠ e) (a c : ℝ) :
    (∑ y ∈ near z, barrier G e a c y) = (2*d : ℝ)*barrier G e a c z +
      if z = 0 then (2*d : ℝ)*a*c else 0 :=
  sum_shift g.equation e z hz a c

variable {p : unitInterval}

/-- Neighbours of the deleted site lose exactly the term at zero. -/
theorem punctured (i : Fin d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (hr : (2*(d:ℝ)-1)*(p:ℝ)=1) (ht : Summable (realKernel d p)) (g : Green G J)
    (h : fits (2*d) p J a) {e : Site d} (he : e ∈ directions d) (x : Site d) :
    fullTau (puncture 0) p e x ≤ (1-(p:ℝ))/(1-(p:ℝ)^2) * (G (x-e) - (p:ℝ)*G x) := by
  obtain ⟨hj,hc,h1,h2,_⟩ := h
  let c := (1-(p:ℝ))/(1-(p:ℝ)^2)
  rw [fullTau_comm]
  refine SeedComparison.compare i p hp hp' hr ht (puncture 0) (deleteIncidenceSet_le _ 0) e
    (barrier G e p c) (barrier_decay g _ _ _) ((barrier_target g he _ _).symm ▸ h1) ?_ x
  intro z hz hu
  have hz0 : z ≠ 0 := by
    intro hzero
    subst z
    rw [fullTau_comm, isolated p he,barrier_zero g he] at hu
    exact (not_lt_of_ge (mul_nonneg hc ((mul_nonneg hp.le (sub_nonneg.mpr hj)).trans h2))) hu
  have hs := barrier_sum g hz p c
  rw [ite_eq_right hz0,add_zero] at hs
  by_cases hn : (lattice d).Adj z 0
  · refine Or.inr ⟨0,(near_mem z 0).mpr hn,fun y => puncture_adj z y hz0,?_⟩
    have hm : z ∈ directions d := by simpa only [lattice_adj,sub_zero] using hn.symm
    have h3 := offzero i hj g.square g.neighbor g.equation (z-e) (sub_ne_zero.mpr hz)
    have h4 : (p:ℝ)*(G (z-e) - (p:ℝ)*G z) ≤ J-1-(p:ℝ)*J := by
      rw [g.neighbor _ hm]
      exact (mul_le_mul_of_nonneg_left
        ((sub_le_self _ (mul_nonneg hp.le (sub_nonneg.mpr hj))).trans h3) hp.le).trans h2
    rw [hs,barrier_zero g he,barrier]
    linarith only [mul_le_mul_of_nonneg_left h4 (show 0 ≤ c from hc)]
  · refine Or.inl ⟨?_,hs.le⟩
    intro y
    rw [puncture_adj z y hz0]
    exact and_iff_left_of_imp fun hzy hzero => hn (hzero ▸ hzy)

/-- In the single-edge problem the only defective row away from the target
is zero. The charge a makes the missing term pay both the pole and the
loss of the incident bond in the degree coefficient. -/
theorem cut (i : Fin d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (hr : (2*(d:ℝ)-1)*(p:ℝ)=1) (ht : Summable (realKernel d p)) (g : Green G J)
    (h : fits (2*d) p J a) {e : Site d} (he : e ∈ directions d) :
    fullTau ((lattice d).deleteEdges {s(0,e)}) p 0 e ≤ bypass p J := by
  obtain ⟨_,hc,_,_,h1,h2,h3⟩ := h
  let c := (1-(p:ℝ))/(1-(p:ℝ)^2)
  refine le_trans (SeedComparison.compare i p hp hp' hr ht _ (deleteEdges_le _) e
    (barrier G e a c) (barrier_decay g _ _ _) ?_ ?_ 0) ?_
  · rw [barrier_target g he]
    exact h1
  · intro z hz _
    have hs := barrier_sum g hz a c
    by_cases hz0 : z = 0
    · subst z
      have ha : (lattice d).Adj 0 e := by rwa [lattice_adj,sub_zero]
      refine Or.inr ⟨e,(near_mem _ _).mpr ha,?_,?_⟩
      · intro y
        simpa only [true_implies,eq_self] using cut_adj e 0 y hz
      · rw [hs,ite_eq_left rfl,barrier_zero g he,barrier_target g he]
        linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ c from hc)]
    · rw [ite_eq_right hz0,add_zero] at hs
      refine Or.inl ⟨?_,hs.le⟩
      intro y
      simp only [cut_adj e z y hz,hz0,false_implies,and_true]
  · rw [barrier_zero g he]
    exact h3

/-- The starting probability estimates now follow from Green data. -/
theorem cavity (i : Fin d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) ≤ 1/2)
    (hr : (2*(d:ℝ)-1)*(p:ℝ)=1) (ht : Summable (realKernel d p)) (w : GreenInput d L R Z)
    (budget : ∀ J, L ≤ J → J ≤ R → fits (2*d) p J a) :
    CavityInput (susceptibility d p) (2*d) p L R Z := by
  obtain ⟨G,J,g,hL,hR,hZ⟩ := w
  have ha : axis i ∈ directions d := (mem_directions _).mpr (.inl ⟨i,rfl⟩)
  have hadj : (lattice d).Adj 0 (axis i) := by rwa [lattice_adj,sub_zero]
  have hb := budget J hL hR
  have hp1 : (p:ℝ) < 1 := hp'.trans_lt (by norm_num)
  refine ⟨positive p ht,J,_,_,_,_,hL,hR,hZ,cut i hp hp1 hr ht g hb ha,
    realKernel_nonneg d p (axis i),?_,?_,reciprocal p hp' ht i⟩
  · rw [realKernel_eq]
    exact fullTau_adj_bypass _ p hadj
  · exact SeedPairs.pairs_bound (t := fullTau (puncture 0) p) g.square g.origin g.neighbor
      g.equation (fun _ _ _ => measureReal_nonneg) (fun _ he => isolated p he)
      (fun _ he z _ => punctured i hp hp1 hr ht g hb he z)

end PercolationIR.SeedHarmonic
