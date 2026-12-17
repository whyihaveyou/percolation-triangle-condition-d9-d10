import PercolationIR.SeedHarmonic
import PercolationIR.WalkCore
import PercolationIR.WalkConvolution
import PercolationIR.WalkAxis
import PercolationIR.WalkTonelli
import PercolationIR.WalkDiagonal

/-! Conversion of two numerical estimates on the return probabilities into
all deterministic Green function data used for the starting susceptibility. -/
noncomputable section
namespace PercolationIR.WalkReturn
open BoxExhaustion WalkCore SeedHarmonic
variable {d : ℕ} {L R Z : ℝ}

def visits (d : ℕ) (z : Site d) : ℝ := ∑' k, walk d k z

def ReturnBounds (d : ℕ) (L R Z : ℝ) : Prop :=
  Summable (fun k : ℕ => ((k:ℝ)+1)*walk d k 0) ∧
  L ≤ visits d 0 ∧ visits d 0 ≤ R ∧ (∑' k : ℕ, ((k:ℝ)+1)*walk d k 0) ≤ Z

theorem square (h : Summable (fun k : ℕ => ((k:ℝ)+1)*walk d k 0)) :
    (∀ z, Summable (fun k => walk d k z)) ∧
    HasSum (fun z => visits d z ^ 2) (∑' k : ℕ, ((k:ℝ)+1)*walk d k 0) := by
  have hs := WalkDiagonal.double (r := fun k => walk d k 0) (fun k => walk_nonneg d k 0) h
  exact WalkTonelli.squares (walk d) (walk_nonneg d) (fun k => walk d k 0) _
    (fun k l => WalkConvolution.square_sum k l) hs

theorem neighbor (h : Summable (fun k => walk d k 0)) (e : Site d) (he : e ∈ directions d) :
    visits d e = visits d 0 - 1 := by
  have heq : (∑' k, walk d k e) = ∑' k, walk d (k+1) 0 := tsum_congr (fun k => WalkAxis.neighbor k he)
  unfold visits
  rw [heq,h.tsum_eq_zero_add,walk,ite_eq_left rfl]
  ring

theorem equation (i : Fin d) (h : ∀ z, Summable (fun k => walk d k z)) (z : Site d) :
    ∑ e ∈ directions d, visits d (z-e) = (2*d : ℝ)*(visits d z - if z = 0 then 1 else 0) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have hm := Summable.tsum_finsetSum (f := fun e k => walk d k (z-e)) (s := directions d)
    (fun e _ => h (z-e))
  unfold visits
  rw [← hm,(h z).tsum_eq_zero_add,walk,add_sub_cancel_left,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [walk,mul_div_cancel₀ _ (by positivity : (2*(d:ℝ)) ≠ 0)]

/-- The Bernoulli model enters only after this conversion. -/
theorem green (i : Fin d) (h : ReturnBounds d L R Z) : GreenInput d L R Z := by
  obtain ⟨hs,hl,hr,hz⟩ := h
  obtain ⟨hc,hq⟩ := square hs
  exact ⟨visits d,visits d 0,⟨hq.summable,rfl,neighbor (hc 0),equation i hc⟩,hl,hr,
    hq.tsum_eq.trans_le hz⟩

end PercolationIR.WalkReturn
