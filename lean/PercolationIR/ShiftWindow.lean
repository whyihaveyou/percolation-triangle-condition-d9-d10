import PercolationIR.LatticeApplication

/-! # A shifted-only criterion for the lattice susceptibility exponent

All analytic input is a uniform bound on finite sums of the shifted triangle.
The ordinary pair bound is obtained by packing three disjoint slices into a
single test set. The Russo and critical-limit arguments use the existing
lattice application with constant bootstrap function `-1`.
-/
noncomputable section
open Set
open scoped Classical
namespace PercolationIR.ShiftWindow
open BoxExhaustion KernelLimit LatticeApplication

/-- The sole window hypothesis. There is no condition at or above `critical d`. -/
def Shifted (d : ℕ) (s P u : ℝ) : Prop :=
  ∀ p ∈ Icc s P, p < (critical d : ℝ) → ∀ e ∈ directions d,
    ∀ F : Finset (Site d × Site d),
      ∑ xy ∈ F, shiftedTriangleTerm (realKernel d p) e xy ≤ u

/-- Each of the three slices contributes the pair sum plus `t e`.
Assign `(0,0)` to the first slice, `(e,e)` to the diagonal, and `(0,e)`
to the last slice. No positivity or infinite rearrangement is required. -/
theorem pair_of_shifted {G : Type*} [AddCommGroup G] {t : G → ℝ} {e : G} {u : ℝ}
    (ht : t 0 = 1) (he : e ≠ 0)
    (h : ∀ F : Finset (G × G), ∑ xy ∈ F, shiftedTriangleTerm t e xy ≤ u)
    (S : Finset G) (h0 : 0 ∉ S) (hE : e ∉ S) :
    ∑ x ∈ S, t x * t (e-x) ≤ u / 3 - t e := by
  let A := (insert 0 S).image (fun x => ((0 : G), x))
  let D := (insert e S).image (fun x => (x, x))
  let C := (insert 0 S).image (fun x => (x, e))
  have hne : e ∉ insert 0 S := by simp [he, hE]
  have hnz : (0 : G) ∉ insert e S := by simp [Ne.symm he, h0]
  have had : Disjoint A D := by
    refine Finset.disjoint_left.mpr ?_
    intro z ha hd
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hd
    have hy0 : y = 0 := congrArg Prod.fst hyx
    exact hnz (hy0 ▸ hy)
  have hac : Disjoint A C := by
    refine Finset.disjoint_left.mpr ?_
    intro z ha hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, hyx⟩ := Finset.mem_image.mp hc
    have hxe : x = e := (congrArg Prod.snd hyx).symm
    exact hne (hxe ▸ hx)
  have hdc : Disjoint D C := by
    refine Finset.disjoint_left.mpr ?_
    intro z hd hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hc
    have hye : y = e := (congrArg Prod.fst hyx : y = x).trans
      (congrArg Prod.snd hyx : e = x).symm
    exact hne (hye ▸ hy)
  have hall := h (A ∪ D ∪ C)
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hac, hdc⟩),
    Finset.sum_union had] at hall
  unfold A D C at hall
  rw [Finset.sum_image (fun _ _ _ _ eq => congrArg Prod.snd eq),
    Finset.sum_image (fun _ _ _ _ eq => congrArg Prod.fst eq),
    Finset.sum_image (fun _ _ _ _ eq => congrArg Prod.fst eq),
    Finset.sum_insert h0, Finset.sum_insert hE, Finset.sum_insert h0] at hall
  simp only [shiftedTriangleTerm, sub_zero, sub_self, ht, one_mul, mul_one] at hall
  linarith only [hall]

variable {d : ℕ} {s P u n cap bound : ℝ}

/-- No independent pair estimate or bootstrap assumption is needed. -/
theorem analytic (hs : 0 ≤ s) (h : Shifted d s P u) :
    AnalyticWindow d (fun _ => -1) s P (u / 3 - s) u := by
  refine ⟨by norm_num, fun _ _ _ => continuousOn_const, fun _ _ _ _ => by norm_num,
    ?_, fun p hp hc _ => h p hp hc⟩
  intro p hp hc _ e he S h0 hE
  let r : unitInterval := ⟨p, hs.trans hp.1, hc.le.trans (critical d).property.2⟩
  have hr : realKernel d p = kernel (lattice d) r := realKernel_eq d r
  have ht : realKernel d p 0 = 1 := by rw [hr]; exact fullTau_self _ _ _
  have ha : (lattice d).Adj 0 e := (lattice_adj _ _).mpr (by rwa [sub_zero])
  have hse : s ≤ realKernel d p e := by rw [hr]; exact hp.1.trans (adjacent_lower r ha)
  exact (pair_of_shifted ht ha.ne.symm (h p hp hc e he) S h0 hE).trans
    (sub_le_sub_left hse _)

/-- The lattice prefix includes the actual box comparison and deletion law. -/
theorem toPrefix (h : Shifted d s P u) (i : Fin d) (hs : 0 < s)
    (sh : Sharpness d s) (hP : P ≤ 1/2) (hn : 2*(d:ℝ) = n) :
    PrefixWindow (susceptibility d) (fun _ => -1) (realKernel d)
      (realKernel d (critical d)) (directions d) (critical d) s P n (u/3-s) u :=
  prefix_of_lattice (analytic hs.le h) i hs sh hP hn

/-- Sharper than the direct first-edge estimate, with the star inequality
supplied by the actual lattice. The remaining checks are scalar arithmetic. -/
theorem triangle_of_result
    (w : PrefixWindow (susceptibility d) (fun _ => -1) (realKernel d)
      (realKernel d (critical d)) (directions d) (critical d) s P n (u/3-s) u)
    (r : Result (susceptibility d) (critical d) s P n u cap)
    (hs : 0 ≤ s) (hn : 1 ≤ n) (hstart : starCoeff n s = 1)
    (hend : (n-1)*cap^2 ≤ 1) (ht : starCoeff n cap * (u/3) ≤ 1)
    (hb : 0 ≤ u + (1-s)*(u/3-s) - s^2)
    (hr : 1 + starCoeff n cap * (u + (1-s)*(u/3-s) - s^2) ≤ bound) :
    Summable (triangleTerm (realKernel d (critical d))) ∧
    ∑' xy, triangleTerm (realKernel d (critical d)) xy ≤ bound := by
  have star := star_input_of_kernel lattice_adj w.degree hs (critical d).property.2 (realKernel_eq d)
  exact critical_triangle_of_star w r star hs hn hstart hend ht hb hr

/-- Dimension nine. The only hypothesis is the uniform shifted bound. -/
theorem nine_result (h : Shifted 9 (1/17) (3/50) 0.36520) :
    Result (susceptibility 9) (critical 9) (1/17) (3/50) 18 0.36520 0.0599852 ∧
    Summable (triangleTerm (realKernel 9 (critical 9))) ∧
    ∑' xy, triangleTerm (realKernel 9 (critical 9)) xy ≤ 1.428313 := by
  have w := toPrefix (n := 18) h 0 (by norm_num) nine_sharp (by norm_num) (by norm_num)
  have r := PercolationIR.nine (window_input_of_prefix w le_rfl) nine_cavity
  exact ⟨r, triangle_of_result w r (by norm_num) (by norm_num) (by norm_num [starCoeff])
    (by norm_num) (by norm_num [starCoeff]) (by norm_num) (by norm_num [starCoeff])⟩

/-- Dimension ten. The only hypothesis is the uniform shifted bound. -/
theorem ten_result (h : Shifted 10 (1/19) 0.053978375397 0.285) :
    Result (susceptibility 10) (critical 10) (1/19) 0.053978375397 20 0.285 0.053325 ∧
    Summable (triangleTerm (realKernel 10 (critical 10))) ∧
    ∑' xy, triangleTerm (realKernel 10 (critical 10)) xy ≤ 1.326184 := by
  have w := toPrefix (n := 20) h 0 (by norm_num) ten_sharp (by norm_num) (by norm_num)
  have r := PercolationIR.ten (window_input_of_prefix w le_rfl) ten_cavity
  exact ⟨r, triangle_of_result w r (by norm_num) (by norm_num) (by norm_num [starCoeff])
    (by norm_num) (by norm_num [starCoeff]) (by norm_num) (by norm_num [starCoeff])⟩

/-- No pair bound is required for the qualitative conclusions. -/
theorem nine_full (h : Shifted 9 (1/17) (3/50) 0.36520) :
    Conclusion 9 (1/17) (3/50) 18 0.36520 0.0599852 1.428313 :=
  conclusion_of_result (by norm_num) nine_sharp.subcritical (by norm_num) (by norm_num)
    (by norm_num) (nine_result h)

theorem ten_full (h : Shifted 10 (1/19) 0.053978375397 0.285) :
    Conclusion 10 (1/19) 0.053978375397 20 0.285 0.053325 1.326184 :=
  conclusion_of_result (by norm_num) ten_sharp.subcritical (by norm_num) (by norm_num)
    (by norm_num) (ten_result h)

theorem nine_gamma (h : Shifted 9 (1/17) (3/50) 0.36520) :
    GammaOne (susceptibility 9) (critical 9) := (nine_result h).1.2.2.2

theorem ten_gamma (h : Shifted 10 (1/19) 0.053978375397 0.285) :
    GammaOne (susceptibility 10) (critical 10) := (ten_result h).1.2.2.2

/-- A reusable criterion at the non-backtracking start, in particular for
`(d,n,s) = (7,14,1/13)` and `(8,16,1/15)`. The seed `L` and the shifted
bound must still be supplied in those dimensions. The two scalar conditions
on `cap` suffice for the star estimate, without any further diagram input. -/
theorem of_seed {L : ℝ} (hd : 2 ≤ d) (hn : 2*(d:ℝ) = n) (hs : (n-1)*s = 1)
    (h : Shifted d s P u) (hu : u < 1) (hsP : s < P) (hP : P ≤ 1/2)
    (hcap : cap ≤ P) (hsize : n*cap ≤ 2) (hL : 0 < L) (seed : L ≤ susceptibility d s)
    (margin : 1/L < n*(1-u)/(1-s)*(cap-s)) :
    Result (susceptibility d) (critical d) s P n u cap ∧
    Summable (triangleTerm (realKernel d (critical d))) ∧
    ∑' xy, triangleTerm (realKernel d (critical d)) xy ≤
      1 + starCoeff n cap * (u + (1-s)*(u/3-s) - s^2) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hn1 : 1 ≤ n := by linarith only [hn, hd']
  have hn0 : 0 < n - 1 := by linarith only [hn, hd']
  have hs0 : 0 < s := pos_of_mul_pos_right (hs.symm ▸ zero_lt_one : 0 < (n-1)*s) hn0.le
  have hs1 : s < 1 := hsP.trans_le (hP.trans (by norm_num))
  let i : Fin d := ⟨0, by omega⟩
  have sh : Sharpness d s := LatticeSharp.sharp i hs0.le hs1.le
    (StartStrict.summable_of_mul_eq_one (p := ⟨s,hs0.le,hs1.le⟩) hd (by rw [hn]; exact hs))
  have w := toPrefix h i hs0 sh hP hn
  have hi := one_div_le_one_div_of_le hL seed
  rw [one_div] at hi
  have r := window (window_input_of_prefix w le_rfl) (zero_lt_one.trans_le hn1) hu hsP
    (hP.trans_lt (by norm_num)) hcap hi margin
  have hcap0 := (hs0.trans sh.subcritical).trans r.1
  have hcap1 := hcap.trans hP
  have hstart : starCoeff n s = 1 := by
    have hden : 0 < 1+(n-1)*s^2 := by positivity
    rw [starCoeff, div_eq_iff hden.ne', sq, ← mul_assoc, hs, one_mul, one_mul]
    linarith only [hs]
  have hend : (n-1)*cap^2 ≤ 1 := by
    have hc := mul_le_mul hsize hcap1 hcap0.le (by norm_num : (0:ℝ) ≤ 2)
    nlinarith only [hc, sq_nonneg cap]
  have ht : starCoeff n cap * (u/3) ≤ 1 := by
    have hden : 1 ≤ 1+(n-1)*cap^2 := le_add_of_nonneg_right (by positivity)
    have hnum := mul_nonneg (zero_le_one.trans hn1) hcap0.le
    have hle := (div_le_self hnum hden).trans hsize
    have hpos := div_nonneg hnum (zero_le_one.trans hden)
    unfold starCoeff
    exact (mul_le_mul_of_nonneg_left (show u/3 ≤ 1/2 by linarith only [hu]) hpos).trans
      (by linarith only [hle])
  have hb : 0 ≤ u + (1-s)*(u/3-s) - s^2 := by
    obtain ⟨v, hv, hk⟩ := w.kernel s ⟨le_rfl, hsP.le⟩ sh.subcritical (by norm_num)
    have h3 := first_edge_three hk
    have hm : 0 ≤ u/3-s := by linarith only [h3, hv]
    nlinarith only [h3, hv, hs0, mul_nonneg (sub_nonneg.mpr hs1.le) hm,
      mul_nonneg hs0.le (sub_nonneg.mpr hs1.le)]
  exact ⟨r, triangle_of_result w r hs0.le hn1 hstart hend ht hb le_rfl⟩

end PercolationIR.ShiftWindow
