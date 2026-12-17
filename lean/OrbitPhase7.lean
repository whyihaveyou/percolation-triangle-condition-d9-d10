import PercolationIR.PairedGain
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Signed permutation orbits for the paired exit estimate

The average is over permutations of the coordinates and independent signs.
The endpoint and the exit factor always use the same signed permutation.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped Classical
open Finset Real
namespace PercolationIR.OrbitPhase7
open BoxExhaustion FourierContinuity KernelFourier WeightedExit PairedGain

section Mean
variable {α β : Type*} [Fintype α]

/-- The uniform average, with multiplicity if the orbit has stabilizers. -/
def avg (f : α → ℝ) := (∑ a, f a) / (Fintype.card α : ℝ)

theorem avg_congr {f g : α → ℝ} (h : ∀ a, f a = g a) : avg f = avg g :=
  congrArg avg (funext h)

theorem avg_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

@[simp] theorem avg_const [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  have h : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [avg, mul_div_cancel_left₀, h]

theorem avg_add (f g : α → ℝ) : avg (fun a => f a + g a) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_sub (f g : α → ℝ) : avg (fun a => f a - g a) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, sub_div]

theorem avg_mul (c : ℝ) (f : α → ℝ) : avg (fun a => c * f a) = c * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_sum (s : Finset β) (f : β → α → ℝ) :
    avg (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [sum_comm, sum_div]

theorem avg_perm (e : Equiv.Perm α) (f : α → ℝ) : avg (fun a => f (e a)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp e]

theorem avg_zero (e : Equiv.Perm α) (f : α → ℝ) (h : ∀ a, f (e a) = -f a) : avg f = 0 := by
  have hh := avg_perm e f
  simp only [h, avg, sum_neg_distrib, neg_div] at hh
  unfold avg
  linarith only [hh]

theorem avg_nonneg [Nonempty α] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ avg f :=
  (avg_const (α := α) 0).symm.trans_le (avg_mono hf)

theorem avg_abs [Nonempty α] {f : α → ℝ} {a : ℝ} (h : ∀ i, |f i| ≤ a) : |avg f| ≤ a := by
  apply abs_le.mpr
  constructor
  · exact (avg_const (α := α) (-a)).symm.trans_le (avg_mono fun i => (abs_le.mp (h i)).1)
  · exact (avg_mono fun i => (abs_le.mp (h i)).2).trans_eq (avg_const (α := α) a)

/-- Cauchy--Schwarz for the mean of real two-dimensional dot products. -/
theorem avg_CS [Nonempty α] (A B C D : α → ℝ) :
    avg (fun o => A o * C o + B o * D o) ^ 2 ≤
      avg (fun o => A o ^ 2 + B o ^ 2) * avg (fun o => C o ^ 2 + D o ^ 2) := by
  have h (z : ℝ) : 0 ≤ avg (fun o => A o ^ 2 + B o ^ 2) * (z*z) +
      (2*avg (fun o => A o*C o + B o*D o))*z + avg (fun o => C o ^ 2 + D o ^ 2) := by
    have hu : 0 ≤ avg (fun o => (z*z)*(A o ^ 2 + B o ^ 2) +
        (2*z)*(A o*C o + B o*D o) + (C o ^ 2 + D o ^ 2)) := by
      apply avg_nonneg
      intro o
      linarith only [sq_nonneg (z*A o+C o), sq_nonneg (z*B o+D o)]
    rw [avg_add, avg_add, avg_mul, avg_mul] at hu
    linarith only [hu]
  have hu := discrim_le_zero h
  unfold discrim at hu
  linarith only [hu]
end Mean

variable {d : ℕ}
abbrev Orbit (d : ℕ) := Equiv.Perm (Fin d) × (Fin d → Bool)

def freq (k : Fin d → ℝ) (o : Orbit d) (i : Fin d) :=
  if o.2 i then -(k (o.1 i)) else k (o.1 i)

def flip (i : Fin d) : Equiv.Perm (Orbit d) :=
  let f : Orbit d → Orbit d := fun o => (o.1, fun j => if j = i then !(o.2 j) else o.2 j)
  have hf : Function.Involutive f := by
    intro o
    refine Prod.ext rfl ?_
    funext j
    by_cases h : j = i <;> simp [f,h]
  ⟨f,f,hf,hf⟩

theorem flip_self (k : Fin d → ℝ) (o : Orbit d) (i : Fin d) :
    freq k (flip i o) i = -freq k o i := by
  cases h : o.2 i <;> simp [flip, freq, h]

theorem flip_ne (k : Fin d → ℝ) (o : Orbit d) {i j : Fin d} (h : j ≠ i) :
    freq k (flip i o) j = freq k o j := by simp [flip,freq,h]

@[simp] theorem cos_freq (k : Fin d → ℝ) (o : Orbit d) (i : Fin d) :
    cos (freq k o i) = cos (k (o.1 i)) := by unfold freq; split <;> simp

/-- Permute the input slots of the permutation component. -/
def reindex (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Orbit d) where
  toFun o := (σ.trans o.1, o.2)
  invFun o := (σ.symm.trans o.1, o.2)
  left_inv o := by refine Prod.ext ?_ rfl; ext i; simp
  right_inv o := by refine Prod.ext ?_ rfl; ext i; simp

/-- Each slot samples the same coordinate population. -/
theorem slot (f : Fin d → ℝ) (i : Fin d) :
    avg (fun o : Orbit d => f (o.1 i)) = (∑ j, f j) / (d:ℝ) := by
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt))
  have h (j : Fin d) : avg (fun o : Orbit d => f (o.1 j)) = avg (fun o : Orbit d => f (o.1 i)) := by
    simpa [reindex] using avg_perm (reindex (Equiv.swap i j)) (fun o : Orbit d => f (o.1 i))
  have hsum : avg (fun o : Orbit d => ∑ j, f (o.1 j)) = ∑ j, f j := by
    exact (avg_congr fun o : Orbit d => Equiv.sum_comp o.1 f).trans (avg_const _)
  rw [avg_sum] at hsum
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact (eq_div_iff hd).mpr ((mul_comm _ _).trans hsum)

theorem cos_mean (k : Fin d → ℝ) (i : Fin d) :
    avg (fun o => cos (freq k o i)) = s k := by
  simp only [cos_freq]
  exact slot (fun j => cos (k j)) i

private theorem sin_nat (t : ℝ) (m : ℕ) : |sin (t*(m:ℝ))| ≤ (m:ℝ)*|sin t| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, mul_add, mul_one, sin_add, add_mul, one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one t)).trans ih
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

private theorem defect (t : ℝ) : 1-cos t = 2*|sin (t/2)|^2 := by
  rw [sq_abs]
  have h := cos_two_mul' (t/2)
  rw [show 2*(t/2) = t by ring] at h
  linarith only [h, sin_sq_add_cos_sq (t/2)]

/-- Integer harmonics, including negative displacements. -/
theorem cos_integer (t : ℝ) (m : ℤ) : 1-cos (t*(m:ℝ)) ≤ (m:ℝ)^2*(1-cos t) := by
  have h (r : ℕ) : 1-cos (t*(r:ℝ)) ≤ (r:ℝ)^2*(1-cos t) := by
    rw [defect, defect, show t*(r:ℝ)/2 = (t/2)*r by ring]
    have he := pow_le_pow_left₀ (abs_nonneg _) (sin_nat (t/2) r) 2
    linarith only [he]
  cases m with
  | ofNat n => simpa using h n
  | negSucc n => rw [Int.cast_negSucc, mul_neg, cos_neg, neg_sq]; exact h (n+1)

/-- The same orbit element is used across the partial sum. Flipping just
the newly inserted sign kills the cross term in cosine addition. -/
theorem partial_defect (k : Fin d → ℝ) (x : Site d) (S : Finset (Fin d)) :
    1 - avg (fun o => cos (∑ j ∈ S, freq k o j * (x j:ℝ))) ≤
      (∑ j ∈ S, (x j:ℝ)^2) * (1-s k) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let A := fun o => freq k o i * (x i:ℝ)
    let B := fun o => ∑ j ∈ S, freq k o j * (x j:ℝ)
    have hz : avg (fun o => sin (A o)*sin (B o)) = 0 := by
      apply avg_zero (flip i)
      intro o
      have he : B (flip i o) = B o := by
        refine sum_congr rfl fun j hj => ?_
        rw [flip_ne k o (show j ≠ i from ne_of_mem_of_not_mem hj hi)]
      simp only [he,A,flip_self,neg_mul,sin_neg]
    have hstep : avg (fun o => cos (A o)*cos (B o)) ≥
        avg (fun o => cos (A o)+cos (B o)-1) := by
      apply avg_mono
      intro o
      linarith only [mul_nonneg (sub_nonneg.mpr (cos_le_one (A o)))
        (sub_nonneg.mpr (cos_le_one (B o)))]
    rw [avg_sub,avg_add,avg_const] at hstep
    have hi' : avg (fun o => 1-cos (A o)) ≤
        avg (fun o => (x i:ℝ)^2 * (1-cos (freq k o i))) := avg_mono fun o => cos_integer _ _
    rw [avg_sub,avg_const,avg_mul,avg_sub,avg_const,cos_mean] at hi'
    simp only [sum_insert hi]
    change 1 - avg (fun o => cos (A o + B o)) ≤ _
    simp only [cos_add, avg_sub, hz, sub_zero]
    change 1 - avg (fun o => cos (B o)) ≤ _ at ih
    linarith only [hstep,hi',ih]

def C (k : Fin d → ℝ) (x : Site d) := avg fun o => cos (phase (freq k o) x)

theorem abs_C (k : Fin d → ℝ) (x : Site d) : |C k x| ≤ 1 := avg_abs fun _ => abs_cos_le_one _

theorem cosine_second (k : Fin d → ℝ) (x : Site d) : 1 - C k x ≤ rad x * (1-s k) :=
  partial_defect k x univ

def X (k : Fin d → ℝ) (x : Site d) := (1-C k x)/(1-s k)

theorem X_bounds {k : Fin d → ℝ} (hg : 0 < 1-s k) (x : Site d) :
    0 ≤ X k x ∧ X k x ≤ rad x ∧ (1-s k)*X k x ≤ 2 ∧ C k x = 1-(1-s k)*X k x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (abs_C k x)
  unfold X
  rw [mul_div_cancel₀ _ hg.ne']
  refine ⟨div_nonneg (sub_nonneg.mpr h₂) hg.le, (div_le_iff₀ hg).mpr (cosine_second k x), ?_, ?_⟩
  · linarith only [h₁]
  · ring

/-! ## Covariances of coordinates sampled without replacement -/
def cc (k : Fin d → ℝ) (i : Fin d) (o : Orbit d) := cos (freq k o i) - s k
def sn (k : Fin d → ℝ) (i : Fin d) (o : Orbit d) := sin (freq k o i)
def variance (k : Fin d → ℝ) := (∑ i, (cos (k i)-s k)^2)/(d:ℝ)
def sinVar (k : Fin d → ℝ) := (1-s k)*(2-(1-s k))-variance k

theorem cc_mean (k : Fin d → ℝ) (i : Fin d) : avg (cc k i) = 0 := by
  unfold cc
  rw [avg_sub,avg_const,cos_mean,sub_self]

theorem sn_mean (k : Fin d → ℝ) (i : Fin d) : avg (sn k i) = 0 := by
  apply avg_zero (flip i)
  intro o
  rw [sn,flip_self,sin_neg,sn]

theorem cc_square (k : Fin d → ℝ) (i : Fin d) :
    avg (fun o => cc k i o ^ 2) = variance k := by
  simp only [cc,cos_freq]
  exact slot (fun j => (cos (k j)-s k)^2) i

theorem sn_square (k : Fin d → ℝ) (i : Fin d) :
    avg (fun o => sn k i o ^ 2) = sinVar k := by
  have h : avg (fun o => sn k i o ^ 2) = avg (fun o =>
      (1-(s k)^2) - cc k i o ^ 2 - (2*s k)*cc k i o) := by
    refine avg_congr fun o => ?_
    unfold cc sn
    linarith only [sin_sq_add_cos_sq (freq k o i)]
  rw [h,avg_sub,avg_sub,avg_const,avg_mul,cc_mean,cc_square,sinVar]
  ring

theorem var_bounds (hd : 1 < (d:ℝ)) (k : Fin d → ℝ) :
    0 ≤ variance k ∧ variance k ≤ (1-s k)*(2-(1-s k)) := by
  have hd' : 0 < d := by exact_mod_cast (zero_lt_one.trans hd)
  let i : Fin d := ⟨0,hd'⟩
  constructor
  · rw [← cc_square k i]
    exact avg_nonneg fun o => sq_nonneg _
  · apply sub_nonneg.mp
    rw [← sinVar,← sn_square k i]
    exact avg_nonneg fun o => sq_nonneg _

theorem cc_sum (hd : 1 < (d:ℝ)) (k : Fin d → ℝ) (o : Orbit d) :
    ∑ i, cc k i o = 0 := by
  have hd' := (zero_lt_one.trans hd).ne'
  simp only [cc, cos_freq, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Equiv.sum_comp o.1 (fun j => cos (k j)), s, mul_div_cancel₀ _ hd', sub_self]

/-- For distinct slots, the full signed orbit has covariance `-v/(d-1)`.
The permutation argument fixes the first slot and exchanges the other two. -/
theorem cos_cross (hd : 1 < (d:ℝ)) (k : Fin d → ℝ) {i j : Fin d} (hij : j ≠ i) :
    avg (fun o => cc k i o * cc k j o) = -variance k / ((d:ℝ)-1) := by
  let b := avg (fun o => cc k i o * cc k j o)
  have he (l : Fin d) : avg (fun o => cc k i o * cc k l o) =
      (if l = i then variance k - b else 0) + b := by
    by_cases hl : l = i
    · subst l
      rw [ite_eq_left rfl, sub_add_cancel]
      simpa only [sq] using cc_square k i
    rw [ite_eq_right hl, zero_add]
    have h := avg_perm (reindex (Equiv.swap j l)) (fun o => cc k i o * cc k j o)
    simpa only [b,cc,cos_freq,reindex,Equiv.coe_fn_mk,Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hij) (Ne.symm hl),Equiv.swap_apply_left] using h
  have hz : avg (fun o => ∑ l, cc k i o * cc k l o) = 0 := by
    simp only [← mul_sum,cc_sum hd,mul_zero,avg_const]
  rw [avg_sum] at hz
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hz
  change b = _
  apply (eq_div_iff (sub_pos.mpr hd).ne').mpr
  linarith only [hz]

theorem sin_cross (k : Fin d → ℝ) {i j : Fin d} (hij : j ≠ i) :
    avg (fun o => sn k i o * sn k j o) = 0 := by
  apply avg_zero (flip i)
  intro o
  simp only [sn,flip_self,flip_ne k o hij,sin_neg,neg_mul]

/-- A common diagonal and a common off-diagonal determine the second
moment of every weighted coordinate sum. -/
theorem weighted_square (z : Fin d → Orbit d → ℝ) (a : Fin d → ℝ) (v b : ℝ)
    (diag : ∀ i, avg (fun o => z i o ^ 2) = v)
    (off : ∀ i j, j ≠ i → avg (fun o => z i o * z j o) = b) :
    avg (fun o => (∑ i, a i * z i o)^2) = (v-b)*(∑ i, a i ^ 2) + b*(∑ i, a i)^2 := by
  have h (i j : Fin d) : avg (fun o => a i * z i o * (a j * z j o)) =
      (if j = i then (v-b) * a i ^ 2 else 0) + b*a i*a j := by
    have h' : avg (fun o => a i * z i o * (a j * z j o)) =
        a i*a j * avg (fun o => z i o * z j o) := by
      rw [← avg_mul]
      exact avg_congr fun o => by ring
    rw [h']
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl, show avg (fun o => z i o * z i o) = v by simpa only [sq] using diag i]
      ring
    · rw [ite_eq_right hj, off i j hj]; ring
  have hsum : avg (fun o => (∑ i, a i * z i o)^2) =
      ∑ i, ∑ j, avg (fun o => a i * z i o * (a j * z j o)) := by
    simp only [sq,Fintype.sum_mul_sum,avg_sum]
  rw [hsum]
  simp only [h,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum,← sum_mul]
  ring

theorem cos_variance (hd : 1 < (d:ℝ)) (k a : Fin d → ℝ) :
    avg (fun o => (∑ i, a i * cc k i o)^2) =
      ((d:ℝ)*(∑ i, a i ^ 2) - (∑ i, a i)^2)/((d:ℝ)-1) * variance k := by
  rw [weighted_square _ _ _ _ (cc_square k) (fun _ _ h => cos_cross hd k h)]
  have hp := sub_pos.mpr hd
  field_simp
  ring

theorem sin_variance (k a : Fin d → ℝ) :
    avg (fun o => (∑ i, a i * sn k i o)^2) = (∑ i, a i ^ 2) * sinVar k := by
  rw [weighted_square _ _ _ _ (sn_square k) (fun _ _ h => sin_cross k h)]
  ring

/-! ## Fractional signed exits

`pos i` and `neg i` weight the two directions of axis `i`. In particular,
they can be the normalized columns of the paired expansion before splitting.
-/
structure Exits (d : ℕ) where
  pos : Fin d → ℝ
  neg : Fin d → ℝ
  pos_mem : ∀ i, pos i ∈ Set.Icc (0:ℝ) 1
  neg_mem : ∀ i, neg i ∈ Set.Icc (0:ℝ) 1

namespace Exits
variable (a : Exits d)
def m (i : Fin d) := a.pos i + a.neg i
def l (i : Fin d) := a.pos i - a.neg i
def T := ∑ i, a.m i
def r := ∑ i, a.l i ^ 2

theorem T_nonneg : 0 ≤ a.T := sum_nonneg fun i _ => add_nonneg (a.pos_mem i).1 (a.neg_mem i).1

theorem axis_bounds (i : Fin d) :
    a.l i ^ 2 ≤ a.m i ∧ a.l i ^ 2 ≤ 2-a.m i ∧ a.m i ^ 2 + a.l i ^ 2 ≤ 2*a.m i := by
  obtain ⟨hp,hp'⟩ := a.pos_mem i
  obtain ⟨hn,hn'⟩ := a.neg_mem i
  have h₁ := mul_nonneg hp (sub_nonneg.mpr hp')
  have h₂ := mul_nonneg hn (sub_nonneg.mpr hn')
  unfold l m
  refine ⟨?_,?_,?_⟩
  · linarith only [h₁,h₂,mul_nonneg hp hn]
  · linarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hn')]
  · linarith only [h₁,h₂]

/-- For indicators `r` is the number of singly occupied axes. These
inequalities are sufficient without either integrality or vertex splitting. -/
theorem moments : 0 ≤ a.r ∧ a.r ≤ a.T ∧ a.r ≤ 2*(d:ℝ)-a.T ∧
    (∑ i, a.m i ^ 2) ≤ 2*a.T-a.r := by
  refine ⟨sum_nonneg fun _ _ => sq_nonneg _, sum_le_sum fun i _ => (a.axis_bounds i).1, ?_, ?_⟩
  · have hr := sum_le_sum (s := univ) fun i _ => (a.axis_bounds i).2.1
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm _ (2:ℝ)] at hr
    exact hr
  · have hr := sum_le_sum (s := univ) fun i _ => (a.axis_bounds i).2.2
    rw [sum_add_distrib,← mul_sum] at hr
    exact le_sub_iff_add_le.mpr hr

/-- Real part of `Z` after centering, and negative imaginary part of `Z`. -/
def U (k : Fin d → ℝ) (o : Orbit d) := ∑ i, a.m i * cc k i o
def V (k : Fin d → ℝ) (o : Orbit d) := ∑ i, a.l i * sn k i o

theorem U_mean (k : Fin d → ℝ) : avg (a.U k) = 0 := by
  unfold U
  simp only [avg_sum,avg_mul,cc_mean,mul_zero,sum_const_zero]

theorem V_mean (k : Fin d → ℝ) : avg (a.V k) = 0 := by
  unfold V
  simp only [avg_sum,avg_mul,sn_mean,mul_zero,sum_const_zero]

theorem exact_variance (hd : 1 < (d:ℝ)) (k : Fin d → ℝ) :
    avg (fun o => a.U k o ^ 2 + a.V k o ^ 2) =
      ((d:ℝ)*(∑ i, a.m i ^ 2)-a.T^2)/((d:ℝ)-1)*variance k + a.r*sinVar k := by
  unfold U V
  rw [avg_add, cos_variance hd, sin_variance]
  rfl

theorem exit_variance (hd : 1 < (d:ℝ)) (k : Fin d → ℝ) :
    avg (fun o => a.U k o ^ 2 + a.V k o ^ 2) ≤
      (1-s k) * (2 * (2*(d:ℝ)/((d:ℝ)-1)) * min a.T (2*(d:ℝ)-a.T)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := a.moments
  obtain ⟨hv,hv'⟩ := var_bounds hd k
  rw [a.exact_variance hd]
  refine le_trans ?_ (variance_bound hd h₁ h₂ h₃ hv hv')
  refine add_le_add ?_ le_rfl
  exact mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right (sub_pos.mpr hd)).mpr
    (by linarith only [mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg d : (0:ℝ) ≤ d)])) hv

/-- Real part of `w Z`, evaluated before averaging. Both factors are taken
at `freq k o`. The two signs use `θ-kᵢ` and `θ+kᵢ`, respectively. -/
def raw (k : Fin d → ℝ) (x : Site d) (μ : ℝ) (o : Orbit d) :=
  ∑ i, (a.pos i * (cos (phase (freq k o) x - freq k o i) - μ*cos (phase (freq k o) x)) +
        a.neg i * (cos (phase (freq k o) x + freq k o i) - μ*cos (phase (freq k o) x)))

def Q (k : Fin d → ℝ) (x : Site d) (μ : ℝ) := avg (a.raw k x μ)

theorem raw_abs (k : Fin d → ℝ) (x : Site d) {μ : ℝ} (hμ : 0 ≤ μ) (o : Orbit d) :
    |a.raw k x μ o| ≤ (1+μ)*a.T := by
  have hc (t u : ℝ) : |cos t - μ*cos u| ≤ 1+μ := by
    refine (abs_sub _ _).trans (add_le_add (abs_cos_le_one _) ?_)
    rw [abs_mul,abs_of_nonneg hμ]
    exact mul_le_of_le_one_right hμ (abs_cos_le_one _)
  unfold raw T
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (a.pos_mem i).1,abs_of_nonneg (a.neg_mem i).1,
    m,mul_comm (1+μ),add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hc _ _) (a.pos_mem i).1)
    (mul_le_mul_of_nonneg_left (hc _ _) (a.neg_mem i).1)

theorem Q_abs (k : Fin d → ℝ) (x : Site d) {μ : ℝ} (hμ : 0 ≤ μ) :
    |a.Q k x μ| ≤ (1+μ)*a.T := avg_abs (a.raw_abs k x hμ)

theorem raw_center (k : Fin d → ℝ) (x : Site d) (μ : ℝ) (o : Orbit d) :
    a.raw k x μ o = cos (phase (freq k o) x) * a.U k o + sin (phase (freq k o) x) * a.V k o +
      ((s k-μ)*a.T) * cos (phase (freq k o) x) := by
  unfold raw U V T
  simp only [mul_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [cos_sub,cos_add,cc,sn,m,l]
  ring

end Exits

/-! ## Joint covariance of a lattice endpoint and its weighted exits -/

theorem endpoint_var (k : Fin d → ℝ) (x : Site d) :
    avg (fun o => (cos (phase (freq k o) x) - C k x)^2 + sin (phase (freq k o) x)^2) =
      1 - C k x ^ 2 := by
  have h := avg_congr (fun o : Orbit d => show
      (cos (phase (freq k o) x) - C k x)^2 + sin (phase (freq k o) x)^2 =
        (1 + C k x ^ 2) - (2*C k x)*cos (phase (freq k o) x) by
        linarith only [cos_sq_add_sin_sq (phase (freq k o) x)])
  rw [h,avg_sub,avg_const,avg_mul]
  change 1 + C k x ^ 2 - 2*C k x * C k x = _
  ring

namespace Exits
variable (a : Exits d)

theorem joint_mean (k : Fin d → ℝ) (x : Site d) (μ : ℝ) :
    avg (fun o => (cos (phase (freq k o) x) - C k x) * a.U k o +
      sin (phase (freq k o) x) * a.V k o) = a.Q k x μ - ((s k-μ)*a.T) * C k x := by
  calc
    _ = avg (fun o => a.raw k x μ o - ((s k-μ)*a.T)*cos (phase (freq k o) x) -
        C k x*a.U k o) := by
      refine avg_congr fun o => ?_
      rw [a.raw_center]
      ring
    _ = _ := by
      rw [avg_sub,avg_sub,avg_mul,avg_mul,a.U_mean,mul_zero,sub_zero]
      rfl

/-- The numerator is the covariance of the *joint* orbit, including any
correlation between the endpoint and the signed subset of directions. -/
theorem covariance (hd : 1 < (d:ℝ)) (k : Fin d → ℝ) (x : Site d) (μ : ℝ) :
    (a.Q k x μ - ((s k-μ)*a.T)*C k x)^2 ≤
      (1-C k x ^ 2)*((1-s k)*(2*(2*(d:ℝ)/((d:ℝ)-1))*min a.T (2*(d:ℝ)-a.T))) := by
  have h := avg_CS (fun o => cos (phase (freq k o) x) - C k x)
    (fun o => sin (phase (freq k o) x)) (a.U k) (a.V k)
  rw [a.joint_mean k x μ,endpoint_var] at h
  have hC : 0 ≤ 1 - C k x ^ 2 := by
    rw [← endpoint_var]
    exact avg_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact h.trans (mul_le_mul_of_nonneg_left (a.exit_variance hd k) hC)

def H (k : Fin d → ℝ) (x : Site d) (μ : ℝ) := (a.Q k x μ - (s k-μ)*a.T)/(1-s k)

theorem Q_eq {k : Fin d → ℝ} (hg : 0 < 1-s k) (x : Site d) (μ : ℝ) :
    a.Q k x μ = (1-(1-s k)-μ)*a.T + (1-s k)*a.H k x μ := by
  unfold H
  rw [mul_div_cancel₀ _ hg.ne']
  ring

/-- The unscaled inequality includes small or vanishing variance. Only
`g > 0` is needed to recover the normalization used by `Phase`. -/
theorem orbit_phase (hd : 1 < (d:ℝ)) {k : Fin d → ℝ} (hg : 0 < 1-s k)
    (ht : a.T ≤ 2*(d:ℝ)-1) (x : Site d) (μ : ℝ) :
    Phase (2*d) (2*d/((d:ℝ)-1)) (1-s k) μ a.T (X k x) (a.H k x μ) := by
  obtain ⟨hx,_,hx',hc⟩ := X_bounds hg x
  refine ⟨a.T_nonneg,ht,hx,hx',?_⟩
  have hu := a.covariance hd k x μ
  have he : a.Q k x μ - (s k-μ)*a.T * C k x =
      (1-s k) * (a.H k x μ + a.T*(1-(1-s k)-μ)*X k x) := by
    rw [a.Q_eq hg,hc]
    ring
  have hw : 1-C k x^2 = (1-s k)*X k x*(2-(1-s k)*X k x) := by rw [hc]; ring
  rw [he,hw,mul_pow] at hu
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hg)
  exact hu.trans_eq (by ring)
end Exits

/-! ## Rows for `PairedGain` -/

/-- A family of physical endpoints with nonnegative masses and normalized
exits. No summability or second moment is needed to prove `Row.Low`. -/
structure Family (d : ℕ) (ι : Type*) where
  w : ι → ℝ
  x : ι → Site d
  a : ι → Exits d
  last : ∀ i, (a i).T ≤ 2*(d:ℝ)-1

variable {ι κ : Type*} {b : Test} {p μ : ℝ} {k : Fin d → ℝ}

namespace Family
variable (u : Family d ι)

def row (k : Fin d → ℝ) (μ : ℝ) : Row ι where
  w := u.w
  T i := (u.a i).T
  C i := C k (u.x i)
  Q i := (u.a i).Q k (u.x i) μ
  ρ i := rad (u.x i)

theorem row_low (hd : 1 < (d:ℝ)) (hn : b.n = 2*d) (hc : b.c = 2*d/((d:ℝ)-1))
    (hg : 0 < 1-s k) (μ : ℝ) : (u.row k μ).Low b (1-s k) μ := by
  intro i
  obtain ⟨_,hr,_,he⟩ := X_bounds hg (u.x i)
  refine ⟨X k (u.x i), (u.a i).H k (u.x i) μ, ?_, hr, he, (u.a i).Q_eq hg _ μ⟩
  rw [hn,hc]
  exact (u.a i).orbit_phase hd hg (u.last i) _ μ

structure Budget (M : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ u.w i
  summable : Summable u.w
  mass : ∑' i, u.w i ≤ M

structure Second (S : ℝ) : Prop where
  summable : Summable fun i => u.w i * rad (u.x i)
  bound : ∑' i, u.w i * rad (u.x i) ≤ S

theorem row_valid {M : ℝ} (hn : b.n = 2*d) (hμ : 0 ≤ μ) (hw : u.Budget M)
    (k : Fin d → ℝ) : (u.row k μ).Valid b μ M := by
  refine ⟨hw.nonneg,hw.summable,hw.mass,fun i => (u.a i).T_nonneg,?_,
    fun i => abs_C k (u.x i),fun i => (u.a i).Q_abs k _ hμ⟩
  rw [hn]
  exact u.last
end Family

/-! ## Invariance of the actual two-point transform -/
open KernelLimit

def signedSite (o : Orbit d) : Site d ≃+ Site d where
  toFun x j := if o.2 (o.1.symm j) then -x (o.1.symm j) else x (o.1.symm j)
  invFun x i := if o.2 i then -x (o.1 i) else x (o.1 i)
  left_inv x := by
    funext i
    simp only [Equiv.symm_apply_apply]
    split <;> simp_all
  right_inv x := by
    funext i
    simp only [Equiv.apply_symm_apply]
    split <;> simp_all
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    split <;> simp [add_comm]

theorem signed_axis (o : Orbit d) (i : Fin d) :
    signedSite o (axis i) = if o.2 i then -axis (o.1 i) else axis (o.1 i) := by
  funext j
  by_cases h : j = o.1 i
  · subst j
    cases h' : o.2 i <;> simp [signedSite,axis,h']
  · cases h' : o.2 i <;> simp [signedSite,axis,Equiv.symm_apply_eq,h]

theorem signed_directions (o : Orbit d) {x : Site d} (hx : x ∈ directions d) :
    signedSite o x ∈ directions d := by
  rcases (mem_directions _).mp hx with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [signed_axis,mem_directions]
    split
    · exact .inr ⟨_,rfl⟩
    · exact .inl ⟨_,rfl⟩
  · rw [map_neg,signed_axis,mem_directions]
    split
    · rw [neg_neg]; exact .inl ⟨_,rfl⟩
    · exact .inr ⟨_,rfl⟩

theorem signed_adj (o : Orbit d) (x y : Site d) :
    (lattice d).Adj (signedSite o x) (signedSite o y) ↔ (lattice d).Adj x y := by
  rw [lattice_adj,lattice_adj,← map_sub]
  have h : (directions d).image (signedSite o) = directions d :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun _ hx => signed_directions o hx)
      (card_image_of_injective _ (signedSite o).injective).symm.le
  refine ⟨fun hx => ?_,signed_directions o⟩
  have hx' : signedSite o (y-x) ∈ (directions d).image (signedSite o) := by rw [h]; exact hx
  obtain ⟨z,hz,he⟩ := mem_image.mp hx'
  rw [← (signedSite o).injective he]
  exact hz

/-- Signed symmetry is a consequence of graph comparison for Bernoulli
percolation. No invariance of the signed expansion is required. -/
theorem realKernel_signed (o : Orbit d) (p : ℝ) (x : Site d) :
    realKernel d p (signedSite o x) = realKernel d p x := by
  unfold realKernel
  split
  · rename_i hp
    let q : unitInterval := ⟨p,hp⟩
    have h₁ : ∀ ⦃z w⦄, (lattice d).Adj z w →
        (lattice d).Adj ((signedSite o).symm z) ((signedSite o).symm w) := by
      intro z w h
      rw [← signed_adj o]
      simpa only [AddEquiv.apply_symm_apply] using h
    change fullTau (lattice d) q 0 (signedSite o x) = fullTau (lattice d) q 0 x
    apply le_antisymm
    · simpa only [map_zero,AddEquiv.symm_apply_apply] using
        fullTau_le_of_injective (H := lattice d) (J := lattice d) q _
          (signedSite o).symm.injective h₁ 0 (signedSite o x)
    · simpa only [map_zero] using
        fullTau_le_of_injective (H := lattice d) (J := lattice d) q _
          (signedSite o).injective (fun z w => (signed_adj o z w).mpr) 0 x
  · rfl

theorem phase_signed (k : Fin d → ℝ) (o : Orbit d) (x : Site d) :
    phase (freq k o) x = phase k (signedSite o x) := by
  unfold phase
  rw [← Equiv.sum_comp o.1 (fun i => k i * ((signedSite o x) i:ℝ))]
  refine sum_congr rfl fun i _ => ?_
  cases h : o.2 i <;> simp [freq,signedSite,h]

theorem f_signed (p : ℝ) (k : Fin d → ℝ) (o : Orbit d) :
    FourierContinuity.f d p (freq k o) = FourierContinuity.f d p k := by
  change (∑' x, realKernel d p x * cos (phase (freq k o) x)) =
    ∑' x, realKernel d p x * cos (phase k x)
  rw [← (signedSite o).toEquiv.tsum_eq (fun x => realKernel d p x * cos (phase k x))]
  refine tsum_congr fun x => ?_
  change _ = realKernel d p (signedSite o x) * cos (phase k (signedSite o x))
  rw [phase_signed,realKernel_signed]

theorem s_signed (k : Fin d → ℝ) (o : Orbit d) : s (freq k o) = s k := by
  simp only [s,cos_freq,Equiv.sum_comp o.1 (fun i => cos (k i))]

/-! ## Averaging the full scalar equation before estimating the two signs -/

theorem avg_tsum {α : Type} [Fintype α] (z : α → ι → ℝ) (hz : ∀ o, Summable (z o)) :
    avg (fun o => ∑' i, z o i) = ∑' i, avg (fun o => z o i) := by
  unfold avg
  rw [← Summable.tsum_finsetSum (s := univ) (f := z) (fun o _ => hz o),tsum_div_const]

def identityOrbit (d : ℕ) : Orbit d := (Equiv.refl _,fun _ => false)

@[simp] theorem freq_id (k : Fin d → ℝ) : freq k (identityOrbit d) = k := by
  funext i
  simp [freq,identityOrbit]

namespace Family
variable (u : Family d ι)

/-- Unaveraged Fourier transforms, with the real joint phase in `rawQ`. -/
def rawC (k : Fin d → ℝ) := ∑' i, u.w i * cos (phase k (u.x i))
def rawQ (k : Fin d → ℝ) (μ : ℝ) :=
  ∑' i, u.w i * (u.a i).raw k (u.x i) μ (identityOrbit d)

theorem rawC_avg {M : ℝ} (hu : u.Budget M) (k : Fin d → ℝ) (μ : ℝ) :
    avg (fun o => u.rawC (freq k o)) = (u.row k μ).num := by
  let z := fun (o : Orbit d) (i : ι) => u.w i * cos (phase (freq k o) (u.x i))
  have hz (o) : Summable (z o) := by
    refine hu.summable.of_norm_bounded fun i => ?_
    dsimp only [z]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hu.nonneg i)]
    exact mul_le_of_le_one_right (hu.nonneg i) (abs_cos_le_one _)
  refine (avg_tsum z hz).trans (tsum_congr fun i => ?_)
  dsimp only [z]
  rw [avg_mul]
  rfl

theorem rawQ_avg {M : ℝ} (hu : u.Budget M) (k : Fin d → ℝ) (hμ : 0 ≤ μ) :
    avg (fun o => u.rawQ (freq k o) μ) = (u.row k μ).exitSum := by
  let z := fun (o : Orbit d) (i : ι) => u.w i * (u.a i).raw k (u.x i) μ o
  have hz (o) : Summable (z o) := by
    refine (hu.summable.mul_right ((1+μ)*(2*(d:ℝ)-1))).of_norm_bounded fun i => ?_
    dsimp only [z]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hu.nonneg i)]
    exact mul_le_mul_of_nonneg_left (((u.a i).raw_abs k _ hμ o).trans
      (mul_le_mul_of_nonneg_left (u.last i) (add_nonneg zero_le_one hμ))) (hu.nonneg i)
  have he (o : Orbit d) : u.rawQ (freq k o) μ = ∑' i, z o i := by
    simp only [rawQ, z, Exits.raw, freq_id]
  rw [avg_congr he,avg_tsum z hz]
  refine tsum_congr fun i => ?_
  dsimp only [z]
  rw [avg_mul]
  rfl

theorem rawC_zero (k : Fin d → ℝ) (μ : ℝ) : u.rawC 0 = (u.row k μ).mass := by
  simp [rawC,phase,Row.mass,row]

theorem rawQ_zero (k : Fin d → ℝ) (μ : ℝ) : u.rawQ 0 μ = (1-μ)*(u.row k μ).count := by
  unfold rawQ Row.count
  rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  change u.w i * (u.a i).raw 0 (u.x i) μ (identityOrbit d) = (1-μ)*(u.w i*(u.a i).T)
  rw [Exits.raw,freq_id,Exits.T,mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  simp [phase,Exits.m]
  ring
end Family

variable {u : Family d ι} {v : Family d κ}

/-- The only Fourier equation required of the physical rows is the original
real scalar equation at each frequency. `rawQ` contains the joint phase. -/
def RawIdentity (b : Test) (p μ : ℝ) (u : Family d ι) (v : Family d κ) : Prop :=
  ∀ k : Fin d → ℝ,
    (1-(b.n*μ/(1-μ^2)*(s k-μ) + p/(1-μ^2)*(u.rawQ k μ-v.rawQ k μ))) *
      FourierContinuity.f d p k = 1+u.rawC k-v.rawC k

theorem avg_mul_right {α : Type*} [Fintype α] (z : α → ℝ) (c : ℝ) :
    avg (fun o => z o*c) = avg z*c := by
  simp only [avg,← sum_mul,div_mul_eq_mul_div]

/-- Average the equality, using the signed symmetry of `f`. Individual
coefficient kernels need no invariance hypothesis here. -/
theorem averaged_identity (hμ : 0 ≤ μ) (hu : u.Budget b.E) (hv : v.Budget b.M)
    (he : RawIdentity b p μ u v) (k : Fin d → ℝ) :
    (1-feedback b p μ (1-s k) (u.row k μ) (v.row k μ))*FourierContinuity.f d p k =
      numerator (u.row k μ) (v.row k μ) := by
  have h := avg_congr fun o : Orbit d => he (freq k o)
  simp only [s_signed,f_signed] at h
  rw [avg_mul_right,avg_sub,avg_const,avg_add,avg_const,avg_mul,avg_sub,
    u.rawQ_avg hu k hμ,v.rawQ_avg hv k hμ,avg_sub,avg_add,avg_const,
    u.rawC_avg hu k μ,v.rawC_avg hv k μ] at h
  rw [feedback,sub_sub_cancel,numerator]
  exact h

/-- The identity at zero uses the same families. In particular no separate
zero-frequency comparison of masses and counts is supplied by the model. -/
theorem zero_identity (hd : 1 < (d:ℝ)) (e : Window b p μ)
    (he : RawIdentity b p μ u v) (k : Fin d → ℝ) :
    (1-atZero b p μ (u.row k μ) (v.row k μ))*FourierContinuity.f d p 0 =
      1+(u.row k μ).mass-(v.row k μ).mass := by
  have hs : s (0 : Fin d → ℝ) = 1 := by
    simp [s,div_self (zero_lt_one.trans hd).ne']
  have h := he 0
  rw [hs,u.rawC_zero k μ,v.rawC_zero k μ,u.rawQ_zero k μ,v.rawQ_zero k μ] at h
  have ht (A B : ℝ) : b.n*μ/(1-μ^2)*(1-μ)+p/(1-μ^2)*((1-μ)*A-(1-μ)*B) =
      (b.n*μ+p*(A-B))/(1+μ) := by
    have h₁ := sub_pos.mpr e.mu_lt
    have h₂ : 0 < 1+μ := by linarith only [e.mu_nonneg]
    rw [show 1-μ^2 = (1-μ)*(1+μ) by ring]
    field_simp
  rw [ht] at h
  exact h

/-- Physical input after the paired expansion. All `k` use the same two
families. Only the negative family's second moment enters this application. -/
structure Input (b : Test) (p μ : ℝ) (u : Family d ι) (v : Family d κ) : Prop where
  lower : b.m ≤ μ
  upper : μ ≤ p
  plus : u.Budget b.E
  minus : v.Budget b.M
  second : v.Second b.S
  eqn : RawIdentity b p μ u v

theorem mode (hd : 1 < (d:ℝ)) (hn : b.n = 2*d) (hc : b.c = 2*d/((d:ℝ)-1))
    (hb : b.Checked) (hp : p ≤ b.P) (h : Input b p μ u v) (hg : 0 < 1-s k) :
    Mode b p μ (1-s k) (FourierContinuity.f d p k) (FourierContinuity.f d p 0)
      (u.row k μ) (v.row k μ) := by
  have e : Window b p μ := ⟨hb,h.lower,h.upper,hp⟩
  exact ⟨u.row_valid hn e.mu_nonneg h.plus k, v.row_valid hn e.mu_nonneg h.minus k,
    averaged_identity e.mu_nonneg h.plus h.minus h.eqn k, fun _ =>
      ⟨zero_identity hd e h.eqn k,u.row_low hd hn hc hg μ,v.row_low hd hn hc hg μ,
        h.second.summable,h.second.bound⟩⟩

/-- A real scalar identity and summable physical rows suffice to discharge
all orbit-dependent fields of the actual `PairedGain.Representation`. -/
theorem representation {I J : Type} {u : Family d I} {v : Family d J}
    (hd : 1 < (d:ℝ)) (hn : b.n = 2*d) (hc : b.c = 2*d/((d:ℝ)-1))
    (hb : b.Checked) (hp : p ≤ b.P) (h : Input b p μ u v) : Representation b d p :=
  ⟨μ,h.lower,h.upper,fun k hg => ⟨I,J,u.row k μ,v.row k μ,mode hd hn hc hb hp h hg⟩⟩

open SpatialWindow LatticeApplication

theorem nine {I J : Type} {u : Family 9 I} {v : Family 9 J}
    (hp : p ≤ 3/50) (hc : p < (critical 9 : ℝ)) (h : Input row9 p μ u v) :
    infrared 9 p row9.cap ∧ (⨆ k, (1-s k)*FourierContinuity.f 9 p k) < 1.278338 := by
  apply PairedGain.nine hp hc
  apply representation _ _ _ checked_nine _ h
  · norm_num
  · norm_num [Test.n,row9,pairedNine]
  · norm_num [row9]
  · exact hp.trans_eq (by norm_num [Test.P,row9,pairedNine])

theorem ten {I J : Type} {u : Family 10 I} {v : Family 10 J}
    (hp : p ≤ 0.053978375397) (hc : p < (critical 10 : ℝ)) (h : Input row10 p μ u v) :
    infrared 10 p row10.cap ∧ (⨆ k, (1-s k)*FourierContinuity.f 10 p k) < 1.265305 := by
  apply PairedGain.ten hp hc
  apply representation _ _ _ checked_ten hp h
  · norm_num
  · norm_num [Test.n,row10,pairedTen]
  · norm_num [row10]

/-! ## Actual nearest-neighbour columns, including vanishing endpoint mass -/

/-- Sum over each of the `2d` nearest neighbours exactly once. -/
theorem direction_sum (z : Site d → ℝ) :
    ∑ e ∈ directions d, z e = ∑ i, (z (axis i)+z (-axis i)) := by
  have hA : Function.Injective (axis (d := d)) := by
    intro i j h
    by_contra he
    simpa [axis,he] using congrFun h i
  have hB : Function.Injective (fun i : Fin d => -axis i) :=
    fun _ _ h => hA (neg_injective h)
  have hdis : Disjoint (univ.image (axis (d := d))) (univ.image (fun i : Fin d => -axis i)) := by
    refine disjoint_left.mpr ?_
    intro e he hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,hj⟩ := mem_image.mp hf
    have heq := congrFun hj i
    by_cases h : i = j <;> norm_num [axis,h] at heq
  rw [directions,sum_union hdis,sum_image hA.injOn,sum_image hB.injOn,sum_add_distrib]

theorem axis_phase (k : Fin d → ℝ) (i : Fin d) : phase k (axis i) = k i := by
  simp [phase,axis]

theorem neg_axis_phase (k : Fin d → ℝ) (i : Fin d) : phase k (-axis i) = -k i := by
  simp [phase,axis]

/-- A physical single-exit factor in the real part of the scalar identity. -/
def wave (k : Fin d → ℝ) (μ : ℝ) (x e : Site d) :=
  cos (phase k (x-e)) - μ*cos (phase k x)

def asExits (z : Site d → ℝ) (hz : ∀ e ∈ directions d, z e ∈ Set.Icc (0:ℝ) 1) : Exits d where
  pos i := z (axis i)
  neg i := z (-axis i)
  pos_mem i := hz _ ((mem_directions _).mpr (.inl ⟨i,rfl⟩))
  neg_mem i := hz _ ((mem_directions _).mpr (.inr ⟨i,rfl⟩))

theorem asExits_T {z : Site d → ℝ} (hz : ∀ e ∈ directions d, z e ∈ Set.Icc (0:ℝ) 1) :
    (asExits z hz).T = ∑ e ∈ directions d, z e := (direction_sum z).symm

theorem asExits_raw {z : Site d → ℝ} (hz : ∀ e ∈ directions d, z e ∈ Set.Icc (0:ℝ) 1)
    (k : Fin d → ℝ) (μ : ℝ) (x : Site d) (o : Orbit d) :
    (asExits z hz).raw k x μ o = ∑ e ∈ directions d, z e * wave (freq k o) μ x e := by
  rw [direction_sum]
  simp only [wave,phase_sub,axis_phase,neg_axis_phase,Exits.raw,asExits]
  simp only [sub_neg_eq_add]

/-- A literal subset of the `2d` signed lattice directions. -/
def subsetExits (I : Finset (Site d)) := asExits (d := d) (fun e => if e ∈ I then 1 else 0)
  (by intro e _; split <;> simp)

theorem subset_T {I : Finset (Site d)} (hi : I ⊆ directions d) :
    (subsetExits I).T = I.card := by
  unfold subsetExits
  rw [asExits_T,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hi]
  simp

theorem subset_Q {I : Finset (Site d)} (hi : I ⊆ directions d)
    (k : Fin d → ℝ) (μ : ℝ) (x : Site d) :
    (subsetExits I).Q k x μ = avg (fun o => ∑ e ∈ I, wave (freq k o) μ x e) := by
  apply avg_congr
  intro o
  unfold subsetExits
  rw [asExits_raw]
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hi]

/-- Geometry and column inequalities in the original lattice directions.
`B i` is the endpoint mass. `A i e` includes the factor `μ` multiplying
the paired directional kernel. Only its values on `directions d` matter. -/
structure Columns (d : ℕ) (ι : Type*) (p : ℝ) where
  B : ι → ℝ
  x : ι → Site d
  A : ι → Site d → ℝ
  nonneg : ∀ i, 0 ≤ B i
  entry : ∀ i, ∀ e ∈ directions d, A i e ∈ Set.Icc (0:ℝ) (p*B i)
  total : ∀ i, (∑ e ∈ directions d, A i e) ≤ (2*(d:ℝ)-1)*(p*B i)

namespace Columns
variable (u : Columns d ι p)

def normalize (i : ι) (e : Site d) := u.A i e / (p*u.B i)

theorem normalize_mem (hp : 0 ≤ p) (i : ι) (e : Site d) (he : e ∈ directions d) :
    u.normalize i e ∈ Set.Icc (0:ℝ) 1 := by
  have ht := mul_nonneg hp (u.nonneg i)
  obtain ⟨ha,hb⟩ := u.entry i e he
  unfold normalize
  refine ⟨div_nonneg ha ht,?_⟩
  rcases ht.eq_or_lt with h | h
  · rw [← h,div_zero]; exact zero_le_one
  · exact (div_le_one h).mpr hb

theorem recover (hp : 0 ≤ p) (i : ι) (e : Site d) (he : e ∈ directions d) :
    p*u.B i*u.normalize i e = u.A i e := by
  unfold normalize
  rcases (mul_nonneg hp (u.nonneg i)).eq_or_lt with h | h
  · have hA := (u.entry i e he).1.antisymm ((u.entry i e he).2.trans_eq h.symm)
    rw [← h,zero_mul,hA]
  · exact mul_div_cancel₀ _ h.ne'

theorem normalized_total (hd : 1 < (d:ℝ)) (hp : 0 ≤ p) (i : ι) :
    (∑ e ∈ directions d, u.normalize i e) ≤ 2*(d:ℝ)-1 := by
  unfold normalize
  rw [← sum_div]
  rcases (mul_nonneg hp (u.nonneg i)).eq_or_lt with h | h
  · rw [← h,div_zero]; linarith only [hd]
  · exact (div_le_iff₀ h).mpr (u.total i)

def family (hd : 1 < (d:ℝ)) (hp : 0 ≤ p) : Family d ι where
  x := u.x
  w := u.B
  a i := asExits (u.normalize i) (u.normalize_mem hp i)
  last i := (asExits_T (u.normalize_mem hp i)).trans_le (u.normalized_total hd hp i)

def num (k : Fin d → ℝ) := ∑' i, u.B i*cos (phase k (u.x i))
def out (k : Fin d → ℝ) (μ : ℝ) :=
  ∑' i, ∑ e ∈ directions d, u.A i e * wave k μ (u.x i) e

theorem rawQ_eq (hd : 1 < (d:ℝ)) (hp : 0 ≤ p) (k : Fin d → ℝ) (μ : ℝ) :
    p*(u.family hd hp).rawQ k μ = u.out k μ := by
  unfold Family.rawQ out
  rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  dsimp only [family]
  rw [asExits_raw,freq_id,← mul_assoc,mul_sum]
  exact sum_congr rfl fun e he => by rw [← mul_assoc,u.recover hp i e he]
end Columns

namespace Columns
variable {u : Columns d ι p} {v : Columns d κ p}

/-- Summability of the original, unnormalized joint-phase series is a
consequence of the column inequalities and summability of `B`. -/
theorem out_summable (u : Columns d ι p) (hB : Summable u.B) (k : Fin d → ℝ) (hμ : 0 ≤ μ) :
    Summable (fun i => ∑ e ∈ directions d, u.A i e * wave k μ (u.x i) e) := by
  refine (((hB.mul_left p).mul_left (2*(d:ℝ)-1)).mul_left (1+μ)).of_norm_bounded fun i => ?_
  rw [Real.norm_eq_abs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (u.total i) (add_nonneg zero_le_one hμ))
  rw [mul_sum]
  refine sum_le_sum fun e he => ?_
  have hA := (u.entry i e he).1
  rw [abs_mul,abs_of_nonneg hA,mul_comm (1+μ)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (abs_cos_le_one _) ?_)) hA
  rw [abs_mul,abs_of_nonneg hμ]
  exact mul_le_of_le_one_right hμ (abs_cos_le_one _)

/-- Data *before* normalizing the exits. Both signs use physical columns,
whole-lattice displacement moments and a single unaveraged equation. -/
structure Physical (b : Test) (μ : ℝ) (u : Columns d ι p) (v : Columns d κ p) : Prop where
  lower : b.m ≤ μ
  upper : μ ≤ p
  plusSum : Summable u.B
  plusMass : ∑' i, u.B i ≤ b.E
  minusSum : Summable v.B
  minusMass : ∑' i, v.B i ≤ b.M
  secondSum : Summable fun i => v.B i * rad (v.x i)
  secondBound : ∑' i, v.B i * rad (v.x i) ≤ b.S
  identity : ∀ k : Fin d → ℝ,
    (1-(b.n*μ/(1-μ^2)*(s k-μ) + (u.out k μ-v.out k μ)/(1-μ^2))) *
      FourierContinuity.f d p k = 1+u.num k-v.num k

theorem toInput (hd : 1 < (d:ℝ)) (hp : 0 ≤ p) (h : Physical b μ u v) :
    Input b p μ (u.family hd hp) (v.family hd hp) := by
  refine ⟨h.lower,h.upper,⟨u.nonneg,h.plusSum,h.plusMass⟩,⟨v.nonneg,h.minusSum,h.minusMass⟩,
    ⟨h.secondSum,h.secondBound⟩,?_⟩
  intro k
  have he := h.identity k
  have hr (q : ℝ) : p*q/(1-μ^2) = p/(1-μ^2)*q := by ring
  rw [← u.rawQ_eq hd hp,← v.rawQ_eq hd hp,← mul_sub,hr] at he
  exact he

/-- Construct the paired representation directly from the physical columns. -/
theorem physical_representation {I J : Type} {u : Columns d I p} {v : Columns d J p}
    (hd : 1 < (d:ℝ)) (hn : b.n = 2*d) (hc : b.c = 2*d/((d:ℝ)-1))
    (hb : b.Checked) (hp : p ≤ b.P) (h : Physical b μ u v) : Representation b d p :=
  representation hd hn hc hb hp (toInput hd ((hb.hm.trans h.lower).trans h.upper) h)

theorem physical_nine {I J : Type} {u : Columns 9 I p} {v : Columns 9 J p}
    (hp : p ≤ 3/50) (hc : p < (critical 9 : ℝ)) (h : Physical row9 μ u v) :
    infrared 9 p row9.cap ∧ (⨆ k, (1-s k)*FourierContinuity.f 9 p k) < 1.278338 :=
  nine hp hc (toInput (by norm_num) ((checked_nine.hm.trans h.lower).trans h.upper) h)

theorem physical_ten {I J : Type} {u : Columns 10 I p} {v : Columns 10 J p}
    (hp : p ≤ 0.053978375397) (hc : p < (critical 10 : ℝ)) (h : Physical row10 μ u v) :
    infrared 10 p row10.cap ∧ (⨆ k, (1-s k)*FourierContinuity.f 10 p k) < 1.265305 :=
  ten hp hc (toInput (by norm_num) ((checked_ten.hm.trans h.lower).trans h.upper) h)
end Columns

end PercolationIR.OrbitPhase7

#print axioms PercolationIR.OrbitPhase7.cosine_second
#print axioms PercolationIR.OrbitPhase7.cos_cross
#print axioms PercolationIR.OrbitPhase7.Exits.exit_variance
#print axioms PercolationIR.OrbitPhase7.Exits.covariance
#print axioms PercolationIR.OrbitPhase7.Exits.orbit_phase
#print axioms PercolationIR.OrbitPhase7.Family.row_low
#print axioms PercolationIR.OrbitPhase7.Family.row_valid
#print axioms PercolationIR.OrbitPhase7.f_signed
#print axioms PercolationIR.OrbitPhase7.averaged_identity
#print axioms PercolationIR.OrbitPhase7.Columns.physical_representation
#print axioms PercolationIR.OrbitPhase7.Columns.physical_nine
#print axioms PercolationIR.OrbitPhase7.Columns.physical_ten
