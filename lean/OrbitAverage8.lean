import PercolationIR.OrbitPhase7
import Mathlib.Data.Fintype.Perm

/-!
# Joint moments of the signed permutation average

The averaging operator is exactly `OrbitPhase7.avg` on the *whole group*,
not averaging over distinct images and not resampling for the second factor.
The new type `Signed` equips the old set of representatives with the signed
permutation multiplication, without changing any instance on the product type.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped Classical
open Finset Real
namespace PercolationIR.OrbitAverage8
open OrbitPhase7 BoxExhaustion FourierContinuity KernelFourier WeightedExit

variable {d : ℕ}

/-! ## The group and its counting measure -/

@[ext] structure Signed (d : ℕ) where
  data : Orbit d

namespace Signed

def equiv (d : ℕ) : Signed d ≃ Orbit d where
  toFun := Signed.data
  invFun := Signed.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Signed d) := Fintype.ofEquiv (Orbit d) (equiv d).symm

instance : One (Signed d) := ⟨⟨identityOrbit d⟩⟩
instance : Mul (Signed d) := ⟨fun a b => ⟨(a.data.1.trans b.data.1,
  fun i => xor (a.data.2 i) (b.data.2 (a.data.1 i)))⟩⟩
instance : Inv (Signed d) := ⟨fun a => ⟨(a.data.1.symm, fun i => a.data.2 (a.data.1.symm i))⟩⟩

@[simp] theorem mul_perm (a b : Signed d) (i : Fin d) :
    (a*b).data.1 i = b.data.1 (a.data.1 i) := rfl
@[simp] theorem mul_sign (a b : Signed d) (i : Fin d) :
    (a*b).data.2 i = xor (a.data.2 i) (b.data.2 (a.data.1 i)) := rfl
@[simp] theorem one_perm (i : Fin d) : (1 : Signed d).data.1 i = i := rfl
@[simp] theorem one_sign (i : Fin d) : (1 : Signed d).data.2 i = false := rfl
@[simp] theorem inv_perm (a : Signed d) (i : Fin d) :
    a⁻¹.data.1 i = a.data.1.symm i := rfl
@[simp] theorem inv_sign (a : Signed d) (i : Fin d) :
    a⁻¹.data.2 i = a.data.2 (a.data.1.symm i) := rfl

instance : Group (Signed d) where
  mul_assoc a b c := by
    apply Signed.ext
    refine Prod.ext rfl ?_
    funext i
    simp only [mul_sign,mul_perm,Bool.xor_assoc]
  one_mul a := by
    apply Signed.ext
    refine Prod.ext rfl ?_
    funext i
    simp
  mul_one a := by
    apply Signed.ext
    refine Prod.ext rfl ?_
    funext i
    simp
  inv_mul_cancel a := by
    apply Signed.ext
    refine Prod.ext ?_ ?_
    · ext i; simp
    · funext i; simp

theorem card (d : ℕ) : Fintype.card (Signed d) = d.factorial * 2^d := by
  rw [Fintype.card_congr (equiv d)]
  simp only [Orbit,Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin]

theorem avg_data (f : Orbit d → ℝ) : avg (fun a : Signed d => f a.data) = avg f := by
  unfold avg
  rw [Fintype.card_congr (equiv d),show (∑ a : Signed d, f a.data) = ∑ o, f o from
    Equiv.sum_comp (equiv d) f]

theorem avg_left (a : Signed d) (f : Signed d → ℝ) : avg (fun b => f (a*b)) = avg f :=
  avg_perm (Equiv.mulLeft a) f

theorem avg_right (a : Signed d) (f : Signed d → ℝ) : avg (fun b => f (b*a)) = avg f :=
  avg_perm (Equiv.mulRight a) f

theorem avg_inv (f : Signed d → ℝ) : avg (fun b : Signed d => f b⁻¹) = avg f :=
  avg_perm (Equiv.inv (Signed d)) f

/-- The multiplication order is chosen for a left action on frequencies. -/
theorem freq_mul (k : Fin d → ℝ) (a b : Signed d) :
    freq k (a*b).data = freq (freq k b.data) a.data := by
  funext i
  cases h : a.data.2 i <;> cases h' : b.data.2 (a.data.1 i) <;> simp [freq,h,h']

theorem C_group (k : Fin d → ℝ) (x : Site d) :
    C k x = avg (fun a : Signed d => cos (phase (freq k a.data) x)) :=
  (avg_data (fun o => cos (phase (freq k o) x))).symm

theorem C_freq (k : Fin d → ℝ) (r : Orbit d) (x : Site d) : C (freq k r) x = C k x := by
  rw [C_group,C_group,← avg_right (Signed.mk r) (fun a => cos (phase (freq k a.data) x))]
  simp only [freq_mul]

theorem C_site (k : Fin d → ℝ) (r : Orbit d) (x : Site d) : C k (signedSite r x) = C k x := by
  rw [C_group,C_group,← avg_left (Signed.mk r) (fun a => cos (phase (freq k a.data) x))]
  exact avg_congr fun a => by rw [freq_mul,phase_signed (freq k a.data)]

theorem X_freq (k : Fin d → ℝ) (r : Orbit d) (x : Site d) : X (freq k r) x = X k x := by
  rw [X,C_freq,s_signed,X]

theorem X_site (k : Fin d → ℝ) (r : Orbit d) (x : Site d) : X k (signedSite r x) = X k x := by
  rw [X,C_site,X]

end Signed

/-! ## Two ordered slots: sampling without replacement -/

private theorem dimension {i j : Fin d} (hij : j ≠ i) : 1 < (d:ℝ) := by
  have h : 1 < Fintype.card (Fin d) := Fintype.one_lt_card_iff.mpr ⟨j,i,hij⟩
  rw [Fintype.card_fin] at h
  exact_mod_cast h

/-- No symmetry, centering, or factorization assumption on the observable. -/
theorem pair_slot (F : Fin d → Fin d → ℝ) {i j : Fin d} (hij : j ≠ i) :
    avg (fun o : Orbit d => F (o.1 i) (o.1 j)) =
      ((∑ a, ∑ b, F a b) - ∑ a, F a a) / ((d:ℝ)*((d:ℝ)-1)) := by
  let b := avg (fun o : Orbit d => F (o.1 i) (o.1 j))
  let v := (∑ a, F a a) / (d:ℝ)
  have he (l : Fin d) : avg (fun o : Orbit d => F (o.1 i) (o.1 l)) =
      (if l = i then v-b else 0) + b := by
    by_cases hl : l = i
    · subst l
      rw [ite_eq_left rfl,sub_add_cancel]
      exact slot (fun a => F a a) i
    rw [ite_eq_right hl,zero_add]
    have h := avg_perm (reindex (Equiv.swap j l)) (fun o : Orbit d => F (o.1 i) (o.1 j))
    simpa only [b,reindex,Equiv.coe_fn_mk,Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hij) (Ne.symm hl),Equiv.swap_apply_left] using h
  have ht : avg (fun o : Orbit d => ∑ l, F (o.1 i) (o.1 l)) =
      (∑ a, ∑ c, F a c)/(d:ℝ) := by
    refine Eq.trans ?_ (slot (fun a => ∑ c, F a c) i)
    exact avg_congr fun o => Equiv.sum_comp o.1 (F (o.1 i))
  rw [avg_sum] at ht
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,v] at ht
  have hd := dimension hij
  have hd0 := (zero_lt_one.trans hd).ne'
  change b = _
  apply (eq_div_iff (mul_ne_zero hd0 (sub_pos.mpr hd).ne')).mpr
  have ht' := congrArg (fun t : ℝ => t * d) ht
  simp only [add_mul,sub_mul,div_mul_cancel₀ _ hd0] at ht'
  linarith only [ht']

theorem pair_product (f g : Fin d → ℝ) {i j : Fin d} (hij : j ≠ i) :
    avg (fun o : Orbit d => f (o.1 i) * g (o.1 j)) =
      ((∑ a, f a) * (∑ b, g b) - ∑ a, f a*g a) / ((d:ℝ)*((d:ℝ)-1)) := by
  rw [Fintype.sum_mul_sum]
  exact pair_slot (fun a b => f a * g b) hij

/-- Integrate the sign in slot `i` while preserving the other sign and both indices. -/
private theorem half_flip (i : Fin d) (f : Orbit d → ℝ) :
    avg f = avg (fun o => (f o + f (flip i o))/2) := by
  simp only [div_eq_mul_inv,avg_mul_right,avg_add,avg_perm]
  ring

/-- Full ordered two-slot law, including both signs. The signs are independent
conditional on the two sampled indices; the indices are *not* independent. -/
theorem signed_pair (F : Fin d → Bool → Fin d → Bool → ℝ) {i j : Fin d} (hij : j ≠ i) :
    let B := fun a b => ((F a false b false + F a true b false) +
      (F a false b true + F a true b true))/4
    avg (fun o : Orbit d => F (o.1 i) (o.2 i) (o.1 j) (o.2 j)) =
      ((∑ a, ∑ b, B a b) - ∑ a, B a a) / ((d:ℝ)*((d:ℝ)-1)) := by
  intro B
  rw [← pair_slot B hij,half_flip i,half_flip j (fun o =>
    (F (o.1 i) (o.2 i) (o.1 j) (o.2 j) +
      F ((flip i o).1 i) ((flip i o).2 i) ((flip i o).1 j) ((flip i o).2 j))/2)]
  refine avg_congr fun o => ?_
  cases hi : o.2 i <;> cases hj : o.2 j <;>
    simp [B,OrbitPhase7.flip,hij,Ne.symm hij,hi,hj] <;> ring

/-! ## Bilinear coordinate moments, for two possibly different frequencies -/

/-- Both coordinate samples use the same permutation and the same signs. -/
def cosCov (k l : Fin d → ℝ) : ℝ := (∑ i, (cos (k i) - s k)*(cos (l i) - s l)) / (d:ℝ)
def sinCov (k l : Fin d → ℝ) : ℝ := (∑ i, sin (k i)*sin (l i)) / (d:ℝ)

theorem cc_pair (k l : Fin d → ℝ) (i j : Fin d) :
    avg (fun o => cc k i o * cc l j o) =
      if j = i then cosCov k l else -cosCov k l/((d:ℝ)-1) := by
  simp only [cc,cos_freq]
  by_cases hij : j = i
  · subst j
    rw [ite_eq_left rfl]
    exact slot (fun a => (cos (k a)-s k)*(cos (l a)-s l)) i
  rw [ite_eq_right hij,pair_product (fun a => cos (k a)-s k) (fun b => cos (l b)-s l) hij]
  have hd := dimension hij
  have hz : (∑ a, (cos (k a)-s k)) = 0 := by
    simpa only [cc,cos_freq,identityOrbit,Equiv.refl_apply] using cc_sum hd k (identityOrbit d)
  rw [hz,zero_mul,zero_sub,cosCov,neg_div,neg_div,div_div]

theorem sn_pair (k l : Fin d → ℝ) (i j : Fin d) :
    avg (fun o => sn k i o * sn l j o) = if j = i then sinCov k l else 0 := by
  by_cases hij : j = i
  · subst j
    rw [ite_eq_left rfl]
    refine Eq.trans ?_ (slot (fun a => sin (k a)*sin (l a)) i)
    refine avg_congr fun o => ?_
    cases h : o.2 i <;> simp [sn,freq,h]
  rw [ite_eq_right hij]
  apply avg_zero (OrbitPhase7.flip i)
  intro o
  simp only [sn,flip_self,flip_ne l o hij,sin_neg,neg_mul]

theorem cc_sn_pair (k l : Fin d → ℝ) (i j : Fin d) :
    avg (fun o => cc k i o * sn l j o) = 0 := by
  apply avg_zero (OrbitPhase7.flip j)
  intro o
  simp only [sn,cc,cos_freq,flip_self,sin_neg,mul_neg]
  rfl

theorem freq_mean (k : Fin d → ℝ) (i : Fin d) : avg (fun o => freq k o i) = 0 :=
  avg_zero (OrbitPhase7.flip i) _ (fun o => flip_self k o i)

theorem freq_pair (k l : Fin d → ℝ) (i j : Fin d) :
    avg (fun o => freq k o i * freq l o j) =
      if j = i then (∑ a, k a*l a)/(d:ℝ) else 0 := by
  by_cases hij : j = i
  · subst j
    rw [ite_eq_left rfl]
    refine Eq.trans ?_ (slot (fun a => k a*l a) i)
    refine avg_congr fun o => ?_
    cases h : o.2 i <;> simp [freq,h]
  rw [ite_eq_right hij]
  apply avg_zero (OrbitPhase7.flip i)
  intro o
  simp only [flip_self,flip_ne l o hij,neg_mul]

/-- A fourth-order moment, not the product of two second moments. -/
theorem freq_square_pair (k l : Fin d → ℝ) {i j : Fin d} (hij : j ≠ i) :
    avg (fun o => freq k o i ^ 2 * freq l o j ^ 2) =
      ((∑ a, k a ^ 2)*(∑ b, l b ^ 2) - ∑ a, k a ^ 2*l a ^ 2) /
        ((d:ℝ)*((d:ℝ)-1)) := by
  refine Eq.trans ?_ (pair_product (fun a => k a ^ 2) (fun a => l a ^ 2) hij)
  refine avg_congr fun o => ?_
  cases hi : o.2 i <;> cases hj : o.2 j <;> simp [freq,hi,hj]

/-- Polarized coordinate sums. The diagonal and off-diagonal moments `v`, `u`
are evaluated explicitly in the applications below. -/
theorem bilinear (z w : Fin d → Orbit d → ℝ) (a b : Fin d → ℝ) (v u : ℝ)
    (h : ∀ i j, avg (fun o => z i o * w j o) = if j = i then v else u) :
    avg (fun o => (∑ i, a i * z i o)*(∑ j, b j * w j o)) =
      (v-u)*(∑ i, a i*b i) + u*(∑ i, a i)*(∑ j, b j) := by
  have he (i j : Fin d) : avg (fun o => a i * z i o * (b j * w j o)) =
      (if j = i then (v-u) * (a i*b i) else 0) + u*a i*b j := by
    have h' : avg (fun o => a i * z i o * (b j * w j o)) =
        a i*b j * avg (fun o => z i o * w j o) := by
      rw [← avg_mul]
      exact avg_congr fun o => by ring
    rw [h',h]
    by_cases hj : j = i
    · subst j; rw [ite_eq_left rfl,ite_eq_left rfl]; ring
    · rw [ite_eq_right hj,ite_eq_right hj]; ring
  simp only [Fintype.sum_mul_sum,avg_sum]
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum,← sum_mul]

/-- Exact mixed exit covariance for arbitrary fractional exits and two waves.
Neither the two sets of exits nor the two frequencies need to coincide. -/
theorem exit_pair (hd : 1 < (d:ℝ)) (a b : Exits d) (k l : Fin d → ℝ) :
    avg (fun o => a.U k o * b.U l o + a.V k o * b.V l o) =
      ((d:ℝ)*(∑ i, a.m i*b.m i) - a.T*b.T)/((d:ℝ)-1)*cosCov k l +
      (∑ i, a.l i*b.l i)*sinCov k l := by
  unfold Exits.U Exits.V Exits.T
  rw [avg_add,bilinear _ _ _ _ _ _ (cc_pair k l),bilinear _ _ _ _ _ _ (sn_pair k l)]
  have hp := sub_pos.mpr hd
  field_simp
  ring

theorem phase_pair (k l : Fin d → ℝ) (x y : Site d) :
    avg (fun o => phase (freq k o) x * phase (freq l o) y) =
      ((∑ i, k i*l i)/(d:ℝ))*(∑ i, (x i:ℝ)*(y i:ℝ)) := by
  have h := bilinear (fun i o => freq k o i) (fun j o => freq l o j)
    (fun i => (x i:ℝ)) (fun j => (y j:ℝ)) _ _ (freq_pair k l)
  simp only [sub_zero,zero_mul,add_zero] at h
  refine Eq.trans (avg_congr fun o => ?_) h
  unfold phase
  congr 1
  · exact sum_congr rfl fun i _ => mul_comm _ _
  · exact sum_congr rfl fun i _ => mul_comm _ _

/-- `signedSite` acts contragrediently. Inverting every group element
transports the frequency slot formula to the integer lattice. -/
theorem site_pair (x y : Site d) (i j : Fin d) :
    avg (fun o => (signedSite o x i:ℝ) * (signedSite o y j:ℝ)) =
      if j = i then (∑ a, (x a:ℝ)*(y a:ℝ))/(d:ℝ) else 0 := by
  rw [← freq_pair (fun a => (x a:ℝ)) (fun a => (y a:ℝ)) i j,← Signed.avg_data,
    ← Signed.avg_data (fun o => freq (fun a => (x a:ℝ)) o i * freq (fun a => (y a:ℝ)) o j)]
  rw [← Signed.avg_inv (fun a : Signed d => freq (fun b => (x b:ℝ)) a.data i *
    freq (fun b => (y b:ℝ)) a.data j)]
  refine avg_congr fun a => ?_
  simp only [freq,Signed.inv_perm,Signed.inv_sign,signedSite,AddEquiv.coe_mk]
  simp

theorem site_square (x : Site d) (i : Fin d) :
    avg (fun o => (signedSite o x i:ℝ)^2) = rad x/(d:ℝ) := by
  simpa only [sq,ite_true,eq_self,rad] using site_pair x x i i

/-! ## Two arbitrary lattice endpoints at a common frequency -/

/-- Global sign reversal uses a single group element, even when several
observables depend on all coordinates. -/
theorem odd_zero (k : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (h : ∀ t, f (-t) = -f t) :
    avg (fun o => f (freq k o)) = 0 := by
  let r : Signed d := ⟨(Equiv.refl _,fun _ => true)⟩
  have hr (t : Fin d → ℝ) : freq t r.data = -t := by
    funext i
    simp [freq,r]
  rw [← Signed.avg_data]
  apply avg_zero (Equiv.mulLeft r)
  intro a
  change f (freq k (r*a).data) = -f (freq k a.data)
  rw [Signed.freq_mul,hr,h]

theorem phase_neg (k : Fin d → ℝ) (x : Site d) : phase (-k) x = -phase k x := by
  simp only [phase,Pi.neg_apply,neg_mul,sum_neg_distrib]

theorem phase_add (k : Fin d → ℝ) (x y : Site d) : phase k (x+y) = phase k x + phase k y := by
  simp only [phase,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib]

theorem sin_mean (k : Fin d → ℝ) (x : Site d) : avg (fun o => sin (phase (freq k o) x)) = 0 :=
  odd_zero k (fun t => sin (phase t x)) (fun t => by rw [phase_neg,sin_neg])

theorem cos_sin_pair (k : Fin d → ℝ) (x y : Site d) :
    avg (fun o => cos (phase (freq k o) x) * sin (phase (freq k o) y)) = 0 :=
  odd_zero k (fun t => cos (phase t x) * sin (phase t y))
    (fun t => by rw [phase_neg,phase_neg,cos_neg,sin_neg,mul_neg])

theorem cos_cos_pair (k : Fin d → ℝ) (x y : Site d) :
    avg (fun o => cos (phase (freq k o) x) * cos (phase (freq k o) y)) =
      (C k (x-y) + C k (x+y))/2 := by
  simp only [C,phase_sub,phase_add,cos_sub,cos_add,avg_add,avg_sub]
  ring

theorem sin_sin_pair (k : Fin d → ℝ) (x y : Site d) :
    avg (fun o => sin (phase (freq k o) x) * sin (phase (freq k o) y)) =
      (C k (x-y) - C k (x+y))/2 := by
  simp only [C,phase_sub,phase_add,cos_sub,cos_add,avg_add,avg_sub]
  ring

/-- Real dot product of the centered complex phases. The mean imaginary
parts vanish by `sin_mean`; no factorization of the joint law is used. -/
theorem endpoint_pair (k : Fin d → ℝ) (x y : Site d) :
    avg (fun o => (cos (phase (freq k o) x) - C k x)*(cos (phase (freq k o) y) - C k y) +
      sin (phase (freq k o) x)*sin (phase (freq k o) y)) = C k (x-y) - C k x*C k y := by
  calc
    _ = avg (fun o => cos (phase (freq k o) (x-y)) - C k x*cos (phase (freq k o) y) -
        C k y*cos (phase (freq k o) x) + C k x*C k y) := by
      refine avg_congr fun o => ?_
      rw [phase_sub,cos_sub]
      ring
    _ = _ := by
      rw [avg_add,avg_sub,avg_sub,avg_mul,avg_mul,avg_const]
      change C k (x-y) - C k x*C k y - C k y*C k x + C k x*C k y = _
      ring

/-- A sharp two-point inequality, including zero frequency and zero variance. -/
theorem endpoint_covariance (k : Fin d → ℝ) (x y : Site d) :
    (C k (x-y) - C k x*C k y)^2 ≤ (1-C k x^2)*(1-C k y^2) := by
  rw [← endpoint_pair,← endpoint_var,← endpoint_var]
  exact avg_CS _ _ _ _

/-- Normalized version in the same units as the paired low-frequency test. -/
theorem X_covariance {k : Fin d → ℝ} (hg : 0 < 1-s k) (x y : Site d) :
    (X k x + X k y - X k (x-y) - (1-s k)*X k x*X k y)^2 ≤
      X k x*X k y*(2-(1-s k)*X k x)*(2-(1-s k)*X k y) := by
  have h := endpoint_covariance k x y
  rw [(X_bounds hg (x-y)).2.2.2,(X_bounds hg x).2.2.2,(X_bounds hg y).2.2.2] at h
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hg)).mp
  convert h using 1 <;> ring

/-! ## Joint positive semidefiniteness on finite families of sites -/
section Gram
variable {ι : Type*}

/-- A real Gram identity with arbitrary centering. -/
private theorem gram (S : Finset ι) (a : ι → ℝ) (A B : ι → Orbit d → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, a i*a j * avg (fun o => A i o*A j o + B i o*B j o) := by
  have h := avg_nonneg (fun o : Orbit d => add_nonneg
    (sq_nonneg (∑ i ∈ S, a i*A i o)) (sq_nonneg (∑ i ∈ S, a i*B i o)))
  refine h.trans_eq ?_
  simp only [sq,Finset.sum_mul_sum,← sum_add_distrib,avg_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← avg_mul]
  exact avg_congr fun o => by ring

theorem centered_psd (k : Fin d → ℝ) (S : Finset ι) (a : ι → ℝ) (x : ι → Site d) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, a i*a j * (C k (x i-x j) - C k (x i)*C k (x j)) := by
  simp only [← endpoint_pair]
  exact gram S a _ _

theorem C_psd (k : Fin d → ℝ) (S : Finset ι) (a : ι → ℝ) (x : ι → Site d) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, a i*a j * C k (x i-x j) := by
  simp only [C,phase_sub,cos_sub]
  exact gram S a _ _

theorem X_conditionally_nonpos {k : Fin d → ℝ} (hg : 0 < 1-s k)
    (S : Finset ι) (a : ι → ℝ) (x : ι → Site d) (ha : ∑ i ∈ S, a i = 0) :
    ∑ i ∈ S, ∑ j ∈ S, a i*a j * X k (x i-x j) ≤ 0 := by
  simp only [X,← mul_div_assoc,mul_sub,mul_one,← sum_div,sum_sub_distrib]
  rw [← Finset.sum_mul_sum,ha,zero_mul,zero_sub]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (C_psd k S a x)) hg.le

end Gram

/-! ## Dimension eight: the two variance regimes for fractional exits

The small-frequency argument keeps the negative `-r*g^2` term. Thus no
integrality of the smaller of the exit count and its complement is needed.
-/
namespace Eight

variable {k : Fin 8 → ℝ}

theorem hd : 1 < ((8 : ℕ):ℝ) := by norm_num

theorem group_order : Fintype.card (Signed 8) = 10321920 := by
  rw [Signed.card]
  norm_num [Nat.factorial]

theorem defect_pair (k : Fin 8 → ℝ) (i j : Fin 8) :
    avg (fun o => (1-cos (freq k o i))*(1-cos (freq k o j))) =
      (1-s k)^2 + (if j = i then variance k else -variance k/7) := by
  have h : cosCov k k = variance k := by simp only [cosCov,variance,sq]
  have hc := cc_pair k k i j
  rw [h] at hc
  norm_num at hc
  calc
    _ = avg (fun o => (1-s k)^2 + cc k i o*cc k j o -
        (1-s k)*cc k i o - (1-s k)*cc k j o) := by
      exact avg_congr fun o => by unfold cc; ring
    _ = _ := by rw [avg_sub,avg_sub,avg_add,avg_const,hc,avg_mul,avg_mul,cc_mean,cc_mean]; ring

/-- Nonnegativity for two distinct slots forces the variance bound. -/
theorem small_cos_variance (k : Fin 8 → ℝ) : variance k ≤ 7*(1-s k)^2 := by
  have h : 0 ≤ avg (fun o => (1-cos (freq k o 0))*(1-cos (freq k o 1))) :=
    avg_nonneg fun _ => mul_nonneg (sub_nonneg.mpr (cos_le_one _)) (sub_nonneg.mpr (cos_le_one _))
  rw [defect_pair,ite_eq_right (by decide : (1 : Fin 8) ≠ 0)] at h
  linarith only [h]

theorem defect_square (k : Fin 8 → ℝ) (i : Fin 8) :
    (1-s k)^2 ≤ avg (fun o => (1-cos (freq k o i))^2) ∧
      avg (fun o => (1-cos (freq k o i))^2) ≤ 8*(1-s k)^2 := by
  have h := defect_pair k i i
  rw [ite_eq_left rfl] at h
  simp only [← sq] at h
  rw [h]
  exact ⟨le_add_of_nonneg_right (var_bounds hd k).1,by linarith only [small_cos_variance k]⟩

def sigma (a : Exits 8) (k : Fin 8 → ℝ) := avg (fun o => a.U k o ^ 2 + a.V k o ^ 2)

theorem sigma_nonneg (a : Exits 8) (k : Fin 8 → ℝ) : 0 ≤ sigma a k :=
  avg_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem counts (a : Exits 8) :
    0 ≤ a.r ∧ a.r ≤ a.T ∧ a.r ≤ 16-a.T ∧ (∑ i, a.m i ^ 2) ≤ 2*a.T-a.r := by
  have h := a.moments
  norm_num at h
  exact h

/-- Equation (16) with the fractional-exit inequality in place of the
indicator identity. `r` is the sum of squared sign imbalances. -/
theorem sigma_le (a : Exits 8) (k : Fin 8 → ℝ) :
    sigma a k ≤ (a.T*(16-a.T)-8*a.r)/7 * variance k + a.r*sinVar k := by
  have h := a.exact_variance hd k
  norm_num at h
  unfold sigma
  rw [h]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [(counts a).2.2.2])
    (var_bounds hd k).1) le_rfl

private theorem complement (t : ℝ) :
    t*(16-t) = min t (16-t)*(16-min t (16-t)) := by
  rcases le_total t (16-t) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h]; ring

/-- Low band, including the transition at `3/25`. The proof in fact
allows `1/8`, with arbitrary fractional positive and negative directions. -/
theorem low_variance (a : Exits 8) (hg : 1-s k ≤ 1/8) :
    sigma a k ≤ 2*(1-s k)*min a.T (16-a.T) := by
  let t := min a.T (16-a.T)
  let g := 1-s k
  obtain ⟨hr,ht,hc,_⟩ := counts a
  have hrt : 0 ≤ t-a.r := sub_nonneg.mpr (le_min ht hc)
  have hg0 : 0 ≤ g := sub_nonneg.mpr (abs_le.mp (abs_s_le_one k)).2
  have hv := (var_bounds hd k).1
  have h₁ := sigma_le a k
  rw [complement,sinVar] at h₁
  change sigma a k ≤ (t*(16-t)-8*a.r)/7 * variance k + a.r*(g*(2-g)-variance k) at h₁
  have h₂ : variance k ≤ 7*g^2 := small_cos_variance k
  have h₃ := mul_le_mul_of_nonneg_left h₂ (add_nonneg (show 0 ≤ 16*(t-a.r) by positivity) hr)
  have h₄ : 0 ≤ (2-16*g)*g*(t-a.r) :=
    mul_nonneg (mul_nonneg (by change g ≤ 1/8 at hg; linarith only [hg]) hg0) hrt
  change sigma a k ≤ 2*g*t
  linarith only [h₁,h₃,h₄,mul_nonneg (sq_nonneg t) hv]

/-- The joint-price coefficient, retaining the frequency factor. -/
theorem joint_variance (a : Exits 8) (k : Fin 8 → ℝ) :
    sigma a k ≤ a.T*(16-a.T)/7 * ((1-s k)*(2-(1-s k))) := by
  obtain ⟨hr,ht,hc,_⟩ := counts a
  have hT : a.r ≤ a.T*(16-a.T)/7 := by
    rcases le_total a.T 8 with h|h
    · linarith only [ht,hr,mul_nonneg (hr.trans ht) (sub_nonneg.mpr h)]
    · linarith only [hc,hr,mul_nonneg (hr.trans hc) (sub_nonneg.mpr h)]
  obtain ⟨hv,hv'⟩ := var_bounds hd k
  have hs : 0 ≤ sinVar k := sub_nonneg.mpr hv'
  refine (sigma_le a k).trans ?_
  have he := mul_le_mul_of_nonneg_right hT hs
  unfold sinVar at he ⊢
  linarith only [he,mul_nonneg hr hv]

theorem high_variance (a : Exits 8) (k : Fin 8 → ℝ) :
    sigma a k ≤ a.T*(16-a.T)/7 := by
  obtain ⟨hr,ht,hc,_⟩ := counts a
  refine (joint_variance a k).trans (mul_le_of_le_one_right
    (div_nonneg (mul_nonneg (hr.trans ht) (hr.trans hc)) (by norm_num)) ?_)
  linarith only [sq_nonneg (s k)]

theorem exit_covariance (a b : Exits 8) (k l : Fin 8 → ℝ) :
    (avg (fun o => a.U k o*b.U l o + a.V k o*b.V l o))^2 ≤
      (a.T*(16-a.T)/7)*(b.T*(16-b.T)/7) := by
  refine (avg_CS (a.U k) (a.V k) (b.U l) (b.V l)).trans ?_
  exact mul_le_mul (high_variance a k) (high_variance b l) (sigma_nonneg b l)
    ((sigma_nonneg a k).trans (high_variance a k))

/-- Cost at a single endpoint, using the improved small-band constant `b=1`. -/
theorem small_phase (a : Exits 8) (hg : 0 < 1-s k) (hsmall : 1-s k ≤ 1/8)
    (ht : a.T ≤ 15) (x : Site 8) (μ : ℝ) :
    Phase 16 1 (1-s k) μ a.T (X k x) (a.H k x μ) := by
  obtain ⟨hx,_,hx',hc⟩ := X_bounds hg x
  refine ⟨a.T_nonneg,by linarith only [ht],hx,hx',?_⟩
  have h := avg_CS (fun o => cos (phase (freq k o) x) - C k x)
    (fun o => sin (phase (freq k o) x)) (a.U k) (a.V k)
  rw [a.joint_mean k x μ,endpoint_var] at h
  have hn : 0 ≤ 1-C k x^2 := by
    rw [← endpoint_var]
    exact avg_nonneg fun o => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hu := h.trans (mul_le_mul_of_nonneg_left (low_variance a hsmall) hn)
  rw [a.Q_eq hg,hc] at hu
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hg)).mp
  convert hu using 1 <;> ring

/-- The manuscript's two bands, with both endpoints of the overlap included. -/
theorem two_bands (a : Exits 8) (hg : 0 < 1-s k) (ht : a.T ≤ 15)
    (x : Site 8) (μ : ℝ) :
    (1-s k ≤ 3/25 → Phase 16 1 (1-s k) μ a.T (X k x) (a.H k x μ)) ∧
      Phase 16 (16/7) (1-s k) μ a.T (X k x) (a.H k x μ) := by
  refine ⟨fun h => small_phase a hg (h.trans (by norm_num)) ht x μ,?_⟩
  have h := a.orbit_phase hd hg (by norm_num; exact ht) x μ
  norm_num at h ⊢
  exact h

/-- Keep the scalar term and the exit on the same orbit point. `q` can
be the frequency loss `g`, and `α` the coefficient `yp/(1-μ²)`. -/
theorem joint_price (a : Exits 8) (k : Fin 8 → ℝ) (x : Site 8) (μ q α : ℝ) :
    (q*C k x + α*a.Q k x μ)^2 ≤ (q+α*a.T*(s k-μ))^2 + α^2*sigma a k := by
  let m := q+α*a.T*(s k-μ)
  have hmean : avg (fun o => cos (phase (freq k o) x)*(m+α*a.U k o) +
      sin (phase (freq k o) x)*(α*a.V k o)) = q*C k x + α*a.Q k x μ := by
    refine Eq.trans ?_ (show avg (fun o => q*cos (phase (freq k o) x)+α*a.raw k x μ o) = _ by
      rw [avg_add,avg_mul,avg_mul]; rfl)
    refine avg_congr fun o => ?_
    rw [a.raw_center]
    unfold m
    ring
  have hvar : avg (fun o => (m+α*a.U k o)^2+(α*a.V k o)^2) = m^2+α^2*sigma a k := by
    calc
      _ = avg (fun o => m^2+(2*m*α)*a.U k o+α^2*(a.U k o^2+a.V k o^2)) := by
        exact avg_congr fun o => by ring
      _ = _ := by
        rw [avg_add,avg_add,avg_const,avg_mul,avg_mul,a.U_mean,mul_zero,add_zero]
        rfl
  have h := avg_CS (fun o => cos (phase (freq k o) x)) (fun o => sin (phase (freq k o) x))
    (fun o => m+α*a.U k o) (fun o => α*a.V k o)
  rw [hmean,hvar] at h
  simpa only [cos_sq_add_sin_sq,avg_const,one_mul] using h

/-- The squared high-frequency price in `eight-ir4`, for *real* total `T`. -/
theorem high_price (a : Exits 8) (k : Fin 8 → ℝ) (x : Site 8) (μ α A : ℝ)
    (ha : 0 ≤ α) (ha' : α ≤ A) :
    ((1-s k)*C k x + α*a.Q k x μ)^2 ≤
      (1-s k+α*a.T*(s k-μ))^2 + A^2*(a.T*(16-a.T)/7) := by
  refine (joint_price a k x μ (1-s k) α).trans (add_le_add le_rfl ?_)
  exact mul_le_mul (pow_le_pow_left₀ ha ha' 2) (high_variance a k) (sigma_nonneg a k) (sq_nonneg A)

/-! ## The integer-count reduction is made on the original affine price. -/

variable {z : Site 8 → ℝ}

/-- Discard a least coefficient, then take the positive coefficients among
the remaining fifteen. The threshold `c` accounts for the discarded weight. -/
theorem linear_subset (hz : ∀ e ∈ directions 8, z e ∈ Set.Icc (0:ℝ) 1)
    (ht : ∑ e ∈ directions 8, z e ≤ 15) (f : Site 8 → ℝ) :
    ∃ I ⊆ directions 8, I.card ≤ 15 ∧ (∑ e ∈ directions 8, z e*f e) ≤ ∑ e ∈ I, f e := by
  let S := directions 8
  have hS : S.card = 16 := by rw [show S = directions 8 from rfl,card_directions]
  obtain ⟨m,hm,hmin⟩ := S.exists_min_image f (card_pos.mp (hS.symm ▸ by decide))
  let c := max 0 (f m)
  have hc : 0 ≤ c := le_max_left _ _
  have he : (S.erase m).card = 15 := by rw [card_erase_of_mem hm,hS]
  refine ⟨(S.erase m).filter (fun e => 0 < f e),
    (filter_subset _ _).trans (erase_subset _ _), (card_filter_le _ _).trans he.le, ?_⟩
  have hu : (∑ e ∈ S, z e*f e) ≤ ∑ e ∈ S, (max 0 (f e)-c + z e*c) := by
    refine sum_le_sum fun e he' => ?_
    obtain ⟨h₁,h₂⟩ := hz e he'
    have hf : c ≤ max 0 (f e) := max_le_max le_rfl (hmin e he')
    linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (f e)) h₁,
      mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hf)]
  rw [sum_add_distrib,← sum_mul,← sum_erase_add S (fun e => max 0 (f e)-c) hm,
    show max 0 (f m)-c = 0 from sub_self c,add_zero,sum_sub_distrib,sum_const,
    nsmul_eq_mul,he] at hu
  have hp : (∑ e ∈ (S.erase m).filter (fun e => 0 < f e), f e) =
      ∑ e ∈ S.erase m, max 0 (f e) := by
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : 0 < f e
    · rw [ite_eq_left h,max_eq_right h.le]
    · rw [ite_eq_right h,max_eq_left (le_of_not_gt h)]
  rw [hp]
  norm_num at hu
  exact hu.trans (by linarith only [mul_le_mul_of_nonneg_right ht hc])

theorem abs_subset (hz : ∀ e ∈ directions 8, z e ∈ Set.Icc (0:ℝ) 1)
    (ht : ∑ e ∈ directions 8, z e ≤ 15) (q : ℝ) (f : Site 8 → ℝ) :
    ∃ I ⊆ directions 8, I.card ≤ 15 ∧
      |q + ∑ e ∈ directions 8, z e*f e| ≤ |q + ∑ e ∈ I, f e| := by
  rcases le_total 0 (q + ∑ e ∈ directions 8, z e*f e) with h|h
  · obtain ⟨I,hI,hcard,hle⟩ := linear_subset hz ht f
    refine ⟨I,hI,hcard,?_⟩
    rw [abs_of_nonneg h]
    exact (add_le_add le_rfl hle).trans (le_abs_self _)
  · obtain ⟨I,hI,hcard,hle⟩ := linear_subset hz ht (fun e => -f e)
    refine ⟨I,hI,hcard,?_⟩
    rw [abs_of_nonpos h]
    simp only [mul_neg,sum_neg_distrib] at hle
    exact le_trans (by linarith only [hle]) (neg_le_abs _)

/-- For fixed parameters there is a witness among the sixteen integer counts.
This is not a claim that the actual fractional count is an integer. -/
theorem integer_price (hz : ∀ e ∈ directions 8, z e ∈ Set.Icc (0:ℝ) 1)
    (ht : ∑ e ∈ directions 8, z e ≤ 15) (k : Fin 8 → ℝ) (x : Site 8) (μ α A : ℝ)
    (ha : 0 ≤ α) (ha' : α ≤ A) :
    ∃ n : ℕ, n ≤ 15 ∧ ((1-s k)*C k x + α*(asExits z hz).Q k x μ)^2 ≤
      (1-s k+α*n*(s k-μ))^2 + A^2*((n:ℝ)*(16-n)/7) := by
  let f := fun e => α*avg (fun o => wave (freq k o) μ x e)
  have hq : α*(asExits z hz).Q k x μ = ∑ e ∈ directions 8, z e*f e := by
    rw [Exits.Q,funext (asExits_raw hz k μ x)]
    simp only [avg_sum,avg_mul,mul_sum,f]
    exact sum_congr rfl fun e _ => by ring
  obtain ⟨I,hI,hcard,hle⟩ := abs_subset hz ht ((1-s k)*C k x) f
  have hI' : α*(subsetExits I).Q k x μ = ∑ e ∈ I, f e := by
    rw [subset_Q hI,avg_sum,mul_sum]
  rw [← hq,← hI'] at hle
  refine ⟨I.card,hcard,(sq_le_sq.mpr hle).trans ?_⟩
  have h := high_price (subsetExits I) k x μ α A ha ha'
  rw [subset_T hI] at h
  exact h

/-- Applied to one *supplied* physical column. No mass, second-moment, or
series identity for the actual model is asserted by this statement. -/
theorem column_price {ι : Type*} {p : ℝ} (u : Columns 8 ι p) (hp : 0 ≤ p)
    (i : ι) (k : Fin 8 → ℝ) (μ α A : ℝ) (ha : 0 ≤ α) (ha' : α ≤ A) :
    ∃ n : ℕ, n ≤ 15 ∧ ((1-s k)*C k (u.x i) + α*((u.family hd hp).a i).Q k (u.x i) μ)^2 ≤
      (1-s k+α*n*(s k-μ))^2 + A^2*((n:ℝ)*(16-n)/7) := by
  have h := u.normalized_total hd hp i
  norm_num at h
  exact integer_price (u.normalize_mem hp i) h k (u.x i) μ α A ha ha'

end Eight

end PercolationIR.OrbitAverage8

#print axioms PercolationIR.OrbitAverage8.Signed.freq_mul
#print axioms PercolationIR.OrbitAverage8.Signed.avg_left
#print axioms PercolationIR.OrbitAverage8.pair_slot
#print axioms PercolationIR.OrbitAverage8.signed_pair
#print axioms PercolationIR.OrbitAverage8.cc_pair
#print axioms PercolationIR.OrbitAverage8.freq_pair
#print axioms PercolationIR.OrbitAverage8.phase_pair
#print axioms PercolationIR.OrbitAverage8.site_pair
#print axioms PercolationIR.OrbitAverage8.exit_pair
#print axioms PercolationIR.OrbitAverage8.endpoint_covariance
#print axioms PercolationIR.OrbitAverage8.X_covariance
#print axioms PercolationIR.OrbitAverage8.C_psd
#print axioms PercolationIR.OrbitAverage8.centered_psd
#print axioms PercolationIR.OrbitAverage8.X_conditionally_nonpos
#print axioms PercolationIR.OrbitAverage8.Eight.group_order
#print axioms PercolationIR.OrbitAverage8.Eight.defect_pair
#print axioms PercolationIR.OrbitAverage8.Eight.small_cos_variance
#print axioms PercolationIR.OrbitAverage8.Eight.sigma_le
#print axioms PercolationIR.OrbitAverage8.Eight.low_variance
#print axioms PercolationIR.OrbitAverage8.Eight.joint_variance
#print axioms PercolationIR.OrbitAverage8.Eight.high_variance
#print axioms PercolationIR.OrbitAverage8.Eight.exit_covariance
#print axioms PercolationIR.OrbitAverage8.Eight.small_phase
#print axioms PercolationIR.OrbitAverage8.Eight.two_bands
#print axioms PercolationIR.OrbitAverage8.Eight.joint_price
#print axioms PercolationIR.OrbitAverage8.Eight.high_price
#print axioms PercolationIR.OrbitAverage8.Eight.linear_subset
#print axioms PercolationIR.OrbitAverage8.Eight.integer_price
#print axioms PercolationIR.OrbitAverage8.Eight.column_price
