import PercolationIR.SpatialContinuity
import PercolationIR.LatticeApplication

/-! # Concrete analytic window

The two suprema are taken over the actual lattice kernel. At the initial
parameter, spatial constraints alone must give the improved Fourier bound.
The same implication at later points uses the closed Fourier bound. -/
noncomputable section
open Set
open scoped Classical
namespace PercolationIR.SpatialWindow
open BoxExhaustion KernelLimit LatticeApplication FourierContinuity SpatialContinuity WeightedExit

variable {d : ℕ} {p a P m u : ℝ} {ι : Type*} {x : ι → Site d} {cap : ι → ℝ}

def infrared (d : ℕ) (p L : ℝ) := ∀ k, (1 - s k) * f d p k ≤ L

def test (x : ι → Site d) (cap : ι → ℝ) (p : ℝ) := max (error d p) (excess x cap p)

/-- The initial spatial comparison, the uniform gain, and the two local
prefix estimates. No parameter continuity or scalar bootstrap variable is
postulated. -/
structure Estimates (x : ι → Site d) (cap : ι → ℝ) (a P m u : ℝ) : Prop where
  initial : ∀ i, W d a (x i) ≤ cap i
  gain : ∀ p ∈ Icc a P, p < (critical d : ℝ) → (∀ i, W d p (x i) ≤ cap i) →
    (p = a ∨ infrared d p 1.30) → ∃ ε : ℝ, 0 < ε ∧ infrared d p (1.30 - ε) ∧
      ∀ i, W d p (x i) ≤ cap i - ε
  pair : ∀ p ∈ Icc a P, p < (critical d : ℝ) → infrared d p 1.30 →
    ∀ e ∈ directions d, ∀ S : Finset (Site d), 0 ∉ S → e ∉ S →
      ∑ y ∈ S, realKernel d p y * realKernel d p (e-y) ≤ m
  shifted : ∀ p ∈ Icc a P, p < (critical d : ℝ) → infrared d p 1.30 →
    ∀ e ∈ directions d, ∀ F : Finset (Site d × Site d),
      ∑ xy ∈ F, shiftedTriangleTerm (realKernel d p) e xy ≤ u

theorem constraints (hcap : ∀ i, 0 ≤ cap i) (hp : 0 ≤ p) (hc : p < (critical d : ℝ))
    (ht : test x cap p ≤ 0) : infrared d p 1.30 ∧ ∀ i, W d p (x i) ≤ cap i := by
  obtain ⟨hf,hw⟩ := max_le_iff.mp ht
  refine ⟨fun k => sub_nonpos.mp ((le_error (LatticeSharp.real_summable hp hc) k).trans hf),?_⟩
  exact fun i => sub_nonpos.mp ((le_excess (x:=x) hcap (product_summable hp hc) i).trans hw)

variable [Nonempty ι]

theorem strict {ε : ℝ} (he : 0 < ε) (hir : infrared d p (1.30 - ε))
    (hsp : ∀ i, W d p (x i) ≤ cap i - ε) : test x cap p < 0 := by
  refine lt_of_le_of_lt (b := -ε) (max_le ?_ ?_) (neg_neg_of_pos he)
  · exact ciSup_le fun k => by linarith only [hir k]
  · exact ciSup_le fun i => by linarith only [hsp i]

theorem analytic (hcap : ∀ i, 0 ≤ cap i) (ha : 0 ≤ a) (haP : a ≤ P)
    (hac : a < (critical d : ℝ)) (h : Estimates x cap a P m u) :
    AnalyticWindow d (test x cap) a P m u := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨ε,he,hf,hw⟩ := h.gain a ⟨le_rfl,haP⟩ hac h.initial (.inl rfl)
    exact (strict he hf hw).le
  · intro q _ hq
    exact (continuousOn_max (x:=x) hq hcap).mono (Icc_subset_Icc ha le_rfl)
  · intro p hp hc ht
    obtain ⟨hir,hsp⟩ := constraints hcap (ha.trans hp.1) hc ht
    obtain ⟨ε,he,hf,hw⟩ := h.gain p hp hc hsp (.inr hir)
    exact strict he hf hw
  · intro p hp hc ht
    exact h.pair p hp hc (constraints hcap (ha.trans hp.1) hc ht).1
  · intro p hp hc ht
    exact h.shifted p hp hc (constraints hcap (ha.trans hp.1) hc ht).1

/-- The five displacement classes of Table 3, determined by the taxicab
and squared Euclidean distances. -/
def cap9 (x : Site 9) : ℝ :=
  let r := ∑ i, (x i).natAbs
  if r = 0 then 0.139 else if r = 1 then 0.138 else
  if r = 2 then (if rad x = 4 then 0.06251 else 0.0732) else 0.071

abbrev Outside10 := {x : Site 10 // 1 < rad x}

theorem nine (h : Estimates (id : Site 9 → Site 9) cap9 (1/17) (3/50) 0.02838761 0.365189) :
    Conclusion 9 (1/17) (3/50) 18 0.36520 0.0599852 1.39525 := by
  apply nine_lattice (E := test id cap9)
  refine analytic ?_ (by norm_num) (by norm_num) nine_sharp.subcritical h
  intro z
  unfold cap9
  dsimp only
  split_ifs <;> norm_num

theorem ten (h : Estimates (fun z : Outside10 => z.val) (fun _ => 0.046)
    (1/19) 0.053978375397 0.02092135 0.283037) :
    Conclusion 10 (1/19) 0.053978375397 20 0.285 0.053325 1.30364 := by
  have : Nonempty Outside10 := ⟨⟨fun _ => 2, by norm_num [rad]⟩⟩
  exact ten_lattice (analytic (fun _ => by norm_num) (by norm_num) (by norm_num)
    ten_sharp.subcritical h)

end PercolationIR.SpatialWindow
