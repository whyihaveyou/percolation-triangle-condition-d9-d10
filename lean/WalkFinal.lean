import PercolationIR.WalkReturn
import PercolationIR.WalkSandwich

namespace PercolationIR.WalkFinal
open WalkReturn WalkCore

/-- Put a prefix and its remainder over the common denominator `M * D`. -/
private theorem encode {p t : ℝ} {M D A X : ℕ} (h : 0 < (↑(M * D) : ℝ))
    (hp : p * (M : ℝ) = A) (ht : t * (M : ℝ) * D = X) :
    p + t = (↑(A * D + X) : ℝ) / ↑(M * D) := by
  apply (eq_div_iff h.ne').mpr
  push_cast
  rw [add_mul, ← mul_assoc, ← mul_assoc, hp, ht]

/-- Convert integer comparisons for two prefixes and three remainders into
bounds for the ordinary and weighted return series. -/
theorem conclude {d R A B M X Y W D L U Z T : ℕ} {l u v : ℕ → ℝ}
    (hM : 0 < M) (hD : 0 < D) (hT : 0 < T)
    (hp : (∑ r ∈ Finset.range R, walk d r 0) * (M : ℝ) = A)
    (hq : (∑ r ∈ Finset.range R, ((r : ℝ)+1)*walk d r 0) * (M : ℝ) = B)
    (hl : l R * (M : ℝ) * D = X)
    (hu : u R * (M : ℝ) * D = Y)
    (hv : v R * (M : ℝ) * D = W)
    (h0 : ∀ n ≥ R, 0 ≤ l n ∧ 0 ≤ u n ∧ 0 ≤ v n ∧ (n : ℝ)*l n ≤ 10*v n)
    (h1 : ∀ n ≥ R, l n ≤ walk d n 0 + l (n+1))
    (h2 : ∀ n ≥ R, walk d n 0 + u (n+1) ≤ u n)
    (h3 : ∀ n ≥ R, ((n : ℝ)+1)*walk d n 0 + v (n+1) ≤ v n)
    (lo : L*M*D ≤ T*(A*D+X))
    (up : T*(A*D+Y) ≤ U*M*D)
    (zz : T*(B*D+W) ≤ Z*M*D) :
    ReturnBounds d ((L : ℝ)/T) ((U : ℝ)/T) ((Z : ℝ)/T) := by
  obtain ⟨hs, hlo, hup, hzz⟩ := WalkSandwich.sandwich (a := fun n => walk d n 0)
    (fun n => walk_nonneg d n 0) h0 (by norm_num) h1 h2 h3
  have hmd : 0 < (↑(M * D) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hM hD)
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  refine ⟨hs, le_trans ?_ hlo, hup.trans ?_, hzz.trans ?_⟩
  · rw [encode hmd hp hl, div_le_div_iff₀ ht hmd]
    rw [mul_assoc, mul_comm T] at lo
    exact_mod_cast lo
  · rw [encode hmd hp hu, div_le_div_iff₀ hmd ht]
    rw [mul_comm T, mul_assoc U] at up
    exact_mod_cast up
  · rw [encode hmd hq hv, div_le_div_iff₀ hmd ht]
    rw [mul_comm T, mul_assoc Z] at zz
    exact_mod_cast zz

end PercolationIR.WalkFinal
