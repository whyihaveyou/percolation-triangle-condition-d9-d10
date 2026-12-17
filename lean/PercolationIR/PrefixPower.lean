import PercolationIR.WalkAvoid
import PercolationIR.LatticeSharp
import PercolationIR.ShiftWindow

/-! # Nonnegative spatial convolution powers of the true walk prefix

The convolution at displacement `e` is indexed by the successive vertices
in `shiftedTriangleTerm`. We prove summability before using real-valued
infinite sums. The only external estimates needed for the final window
criterion are upper bounds on the first three powers of `envelope`.
-/
noncomputable section
namespace PercolationIR.PrefixPower
open BoxExhaustion KernelLimit LatticeApplication

section Group
variable {G : Type*} [AddCommGroup G] {f g h : G → ℝ}

/-- A nonnegative kernel with finite mass. -/
structure Good (f : G → ℝ) : Prop where
  summable : Summable f
  nonneg : ∀ x, 0 ≤ f x

/-- Spatial convolution, with the first variable measured from zero. -/
def conv (f g : G → ℝ) (z : G) : ℝ := ∑' x, f x * g (z-x)

/-- The three-leg spatial convolution. -/
def cube (f : G → ℝ) : G → ℝ := conv (conv f f) f

omit [AddCommGroup G] in
theorem Good.add (hf : Good f) (hg : Good g) : Good (f + g) :=
  ⟨hf.summable.add hg.summable, fun x => add_nonneg (hf.nonneg x) (hg.nonneg x)⟩

private theorem Good.grid (hf : Good f) (hg : Good g) :
    Summable (fun zx : G × G => f zx.2 * g (zx.1-zx.2)) := by
  let σ : (G × G) ≃ (G × G) :=
    { toFun := fun zx => (zx.2, zx.1-zx.2)
      invFun := fun xy => (xy.2+xy.1, xy.1)
      left_inv := by rintro ⟨z,x⟩; simp
      right_inv := by rintro ⟨x,y⟩; simp }
  exact σ.summable_iff.mpr (hf.summable.mul_of_nonneg hg.summable hf.nonneg hg.nonneg)

theorem Good.slice (hf : Good f) (hg : Good g) (z : G) :
    Summable (fun x => f x * g (z-x)) :=
  (hf.grid hg).prod_factor z

theorem Good.conv (hf : Good f) (hg : Good g) : Good (conv f g) :=
  ⟨(hf.grid hg).prod, fun _ => tsum_nonneg fun _ => mul_nonneg (hf.nonneg _) (hg.nonneg _)⟩

theorem Good.cube (hf : Good f) : Good (cube f) := (hf.conv hf).conv hf

theorem conv_mono {f' g' : G → ℝ} (hf : Good f) (hg : Good g) (hf' : Good f')
    (hg' : Good g') (lf : f ≤ f') (lg : g ≤ g') : conv f g ≤ conv f' g' := by
  intro z
  exact (hf.slice hg z).tsum_le_tsum
    (fun x => mul_le_mul (lf x) (lg (z-x)) (hg.nonneg _) (hf'.nonneg _)) (hf'.slice hg' z)

theorem square_le (hf : Good f) (hg : Good g) (hle : f ≤ g) : conv f f ≤ conv g g :=
  conv_mono hf hf hg hg hle hle

theorem cube_le (hf : Good f) (hg : Good g) (hle : f ≤ g) : cube f ≤ cube g :=
  conv_mono (hf.conv hf) hf (hg.conv hg) hg (square_le hf hg hle) hle

theorem conv_add_left (hf : Good f) (hg : Good g) (hh : Good h) :
    conv (f + g) h = conv f h + conv g h := by
  funext z
  simp only [conv, Pi.add_apply, add_mul]
  exact (hf.slice hh z).tsum_add (hg.slice hh z)

theorem conv_add_right (hf : Good f) (hg : Good g) (hh : Good h) :
    conv f (g + h) = conv f g + conv f h := by
  funext z
  simp only [conv, Pi.add_apply, mul_add]
  exact (hf.slice hg z).tsum_add (hf.slice hh z)

/-- Sum first over the first vertex, then over the second. Nonnegative
Tonelli also proves summability of the original family indexed by pairs. -/
theorem three_hasSum (hf : Good f) (hg : Good g) (hh : Good h) (e : G) :
    HasSum (fun xy : G × G => f xy.1 * g (xy.2-xy.1) * h (e-xy.2))
      (conv (conv f g) h e) := by
  let F (yx : G × G) := f yx.2 * g (yx.1-yx.2) * h (e-yx.1)
  have hn : 0 ≤ F := fun q =>
    mul_nonneg (mul_nonneg (hf.nonneg q.2) (hg.nonneg _)) (hh.nonneg _)
  have hrow (y : G) : HasSum (fun x => F (y,x)) (conv f g y * h (e-y)) :=
    (hf.slice hg y).hasSum.mul_right (h (e-y))
  have hiter : HasSum (fun y => ∑' x, F (y,x)) (conv (conv f g) h e) :=
    ((hf.conv hg).slice hh e).hasSum.congr_fun fun y => (hrow y).tsum_eq
  have hprod : Summable F := (summable_prod_of_nonneg hn).mpr
    ⟨fun y => (hrow y).summable, hiter.summable⟩
  have hs := hprod.hasSum
  rw [hprod.tsum_prod, hiter.tsum_eq] at hs
  exact (Equiv.prodComm G G).hasSum_iff.mpr hs

theorem shifted_hasSum (hf : Good f) (e : G) :
    HasSum (shiftedTriangleTerm f e) (cube f e) := three_hasSum hf hf hf e

variable [DecidableEq G]

/-- The unit of convolution. -/
def delta (x : G) : ℝ := if x = 0 then 1 else 0

/-- Remove the length-zero contribution from a normalized kernel. -/
def off (f : G → ℝ) (x : G) : ℝ := f x - delta x

theorem good_delta : Good (delta : G → ℝ) := by
  refine ⟨(hasSum_ite_eq (0 : G) (1 : ℝ)).summable, fun x => ?_⟩
  unfold delta
  split <;> norm_num

theorem Good.off_good (hf : Good f) (h0 : f 0 = 1) : Good (off f) := by
  refine ⟨hf.summable.sub (good_delta (G := G)).summable, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [off, delta, hx, h0]
  · simpa [off, delta, hx] using hf.nonneg x

theorem delta_conv (f : G → ℝ) : conv delta f = f := by
  funext z
  refine HasSum.tsum_eq ((hasSum_ite_eq (0 : G) (f z)).congr_fun fun x => ?_)
  by_cases hx : x = 0 <;> simp [delta, hx]

theorem conv_delta (f : G → ℝ) : conv f delta = f := by
  funext z
  refine HasSum.tsum_eq ((hasSum_ite_eq z (f z)).congr_fun fun x => ?_)
  by_cases hx : x = z
  · simp [delta, hx]
  · simp [delta, hx, sub_eq_zero, Ne.symm hx]

/-- The three one-leg and three two-leg contributions at a nonzero endpoint. -/
theorem cube_split (hf : Good f) {e : G} (he : e ≠ 0) :
    cube (delta + f) e = 3 * f e + 3 * conv f f e + cube f e := by
  have hd := good_delta (G := G)
  have hs : conv (delta + f) (delta + f) = delta + f + (f + conv f f) := by
    rw [conv_add_left hd hf (hd.add hf), delta_conv, conv_add_right hf hd hf, conv_delta]
  rw [cube, conv_add_right ((hd.add hf).conv (hd.add hf)) hd hf, conv_delta, hs,
    conv_add_left (hd.add hf) (hf.add (hf.conv hf)) hf, conv_add_left hd hf hf,
    conv_add_left hf (hf.conv hf) hf, delta_conv]
  simp only [Pi.add_apply, delta, ite_eq_right he, cube]
  ring

/-- The shifted triangle splits exactly at every nonzero displacement. -/
theorem shifted_split (hf : Good f) (h0 : f 0 = 1) {e : G} (he : e ≠ 0) :
    HasSum (shiftedTriangleTerm f e)
      (3 * f e + 3 * conv (off f) (off f) e + cube (off f) e) := by
  have heq : delta + off f = f := by
    funext x
    simp only [Pi.add_apply, off]
    abel
  have h := cube_split (hf.off_good h0) he
  rw [heq, show off f e = f e by simp [off, delta, he]] at h
  rw [← h]
  exact shifted_hasSum hf e

end Group

section Lattice
variable {d k : ℕ} {p : unitInterval} {P : ℝ} {e : Site d}

/-- The actual length-`k` spatial majorant `W + T * τ`, without Fourier inputs. -/
def envelope (d : ℕ) (p : unitInterval) (P : ℝ) (k : ℕ) : Site d → ℝ :=
  WalkAvoid.W d P k + conv (WalkAvoid.T d P k) (realKernel d p)

theorem good_kernel (hc : (p : ℝ) < (critical d : ℝ)) : Good (realKernel d p) :=
  ⟨LatticeSharp.summable hc, realKernel_nonneg d p⟩

theorem good_short (d k : ℕ) (hP : 0 ≤ P) : Good (WalkAvoid.W d P k) :=
  ⟨summable_of_hasFiniteSupport (WalkAvoid.W_finite d P k), WalkAvoid.W_nonneg hP k⟩

theorem good_tail (d k : ℕ) (hP : 0 ≤ P) : Good (WalkAvoid.T d P k) :=
  ⟨summable_of_hasFiniteSupport (WalkAvoid.T_finite d P k), WalkAvoid.T_nonneg hP k⟩

theorem good_envelope (hc : (p : ℝ) < (critical d : ℝ)) (hp : (p : ℝ) ≤ P) (k : ℕ) :
    Good (envelope d p P k) :=
  (good_short d k (p.property.1.trans hp)).add
    ((good_tail d k (p.property.1.trans hp)).conv (good_kernel hc))

private theorem kernel_zero (d : ℕ) (p : unitInterval) : realKernel d p 0 = 1 := by
  rw [realKernel_eq, kernel, fullTau_self]

theorem off_le_envelope (hk : 0 < k) (hp : (p : ℝ) ≤ P) :
    off (realKernel d p) ≤ envelope d p P k :=
  fun x => (WalkAvoid.prefix_bound hk hp x).2

/-- Both `B` and the term whose three legs are nonzero are controlled
pointwise, with no infrared estimate assumed. -/
theorem powers_le (hk : 0 < k) (hp : (p : ℝ) ≤ P) (hc : (p : ℝ) < (critical d : ℝ)) :
    let a := off (realKernel d p)
    let R := envelope d p P k
    conv a a ≤ conv R R ∧ cube a ≤ cube R := by
  have ha := (good_kernel hc).off_good (kernel_zero d p)
  have hr := good_envelope hc hp k
  have h := off_le_envelope (d := d) hk hp
  exact ⟨square_le ha hr h, cube_le ha hr h⟩

theorem lattice_split (hc : (p : ℝ) < (critical d : ℝ)) (he : e ∈ directions d) :
    let a := off (realKernel d p)
    HasSum (shiftedTriangleTerm (realKernel d p) e)
      (3 * realKernel d p e + 3 * conv a a e + cube a e) := by
  have ha : (lattice d).Adj 0 e := (lattice_adj _ _).mpr (by rwa [sub_zero])
  exact shifted_split (good_kernel hc) (kernel_zero d p) ha.ne.symm

/-- Restoring the direct edge uses the improved first power from `WalkAvoid`.
The two other estimates are bounds on spatial powers of the same envelope. -/
theorem shifted_le (hk : 0 < k) (hp : (p : ℝ) ≤ P) (hP : P ≤ 1)
    (hc : (p : ℝ) < (critical d : ℝ)) (he : e ∈ directions d) {m₁ m₂ m₃ : ℝ}
    (h₁ : envelope d p P k e ≤ m₁)
    (h₂ : conv (envelope d p P k) (envelope d p P k) e ≤ m₂)
    (h₃ : cube (envelope d p P k) e ≤ m₃) (F : Finset (Site d × Site d)) :
    ∑ xy ∈ F, shiftedTriangleTerm (realKernel d p) e xy ≤
      3 * (P + (1-P) * (m₁-P)) + 3 * m₂ + m₃ := by
  have hf := good_kernel hc
  have h := lattice_split hc he
  have hb := powers_le hk hp hc
  have hv := WalkAvoid.neighbour_le hk hp hP he (M := m₁) h₁
  have hn (xy : Site d × Site d) : 0 ≤ shiftedTriangleTerm (realKernel d p) e xy :=
    mul_nonneg (mul_nonneg (hf.nonneg xy.1) (hf.nonneg (xy.2-xy.1))) (hf.nonneg (e-xy.2))
  have hfin := h.summable.sum_le_tsum F (fun xy _ => hn xy)
  rw [h.tsum_eq] at hfin
  exact hfin.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num))
    (mul_le_mul_of_nonneg_left ((hb.1 e).trans h₂) (by norm_num))) ((hb.2 e).trans h₃))

/-- Direct interface to the existing shifted-only window criterion. -/
theorem shifted_window {s u m₁ m₂ m₃ : ℝ} (hk : 0 < k) (hs : 0 ≤ s) (hP : P ≤ 1)
    (hcost : 3 * (P + (1-P) * (m₁-P)) + 3 * m₂ + m₃ ≤ u)
    (h : ∀ p : unitInterval, s ≤ (p : ℝ) → (p : ℝ) ≤ P → (p : ℝ) < (critical d : ℝ) →
      ∀ e ∈ directions d, let R := envelope d p P k
      R e ≤ m₁ ∧ conv R R e ≤ m₂ ∧ cube R e ≤ m₃) :
    ShiftWindow.Shifted d s P u := by
  intro r hr hc e he F
  let p : unitInterval := ⟨r, hs.trans hr.1, hr.2.trans hP⟩
  obtain ⟨h₁,h₂,h₃⟩ := h p hr.1 hr.2 hc e he
  exact (shifted_le hk (p := p) hr.2 hP hc he h₁ h₂ h₃ F).trans hcost

end Lattice
end PercolationIR.PrefixPower
