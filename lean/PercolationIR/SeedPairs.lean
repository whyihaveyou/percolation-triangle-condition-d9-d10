import PercolationIR.Cavity
import PercolationIR.BoxExhaustion

/-! Ordered direction pairs in `triangle-paper/seed.tex`, equation (eq:pairs).
Only the square of the Green function is assumed summable. We combine the
cross terms at each site before summing over sites. -/
noncomputable section
namespace PercolationIR.SeedPairs
open BoxExhaustion

private theorem ordered_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ) :
    ∑ ij ∈ s.offDiag, u ij.1 * u ij.2 = (∑ i ∈ s, u i)^2 - ∑ i ∈ s, u i ^ 2 := by
  have h : ∑ ij ∈ s ×ˢ s, u ij.1 * u ij.2 = (∑ i ∈ s, u i)^2 := by
    rw [Finset.sum_product, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum s u (u i)).symm
  rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _),
    Finset.sum_diag] at h
  rw [← h, add_comm]
  simp only [sq, add_sub_cancel_right]

private theorem ordered_shift {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ)
    (b : ℝ) :
    ∑ ij ∈ s.offDiag, (x ij.1 - b) * (x ij.2 - b) =
      ((∑ i ∈ s, x i) - (s.card : ℝ) * b)^2 -
      ((∑ i ∈ s, x i ^ 2) - 2*b*(∑ i ∈ s, x i) + (s.card : ℝ)*b^2) := by
  rw [ordered_sum s (fun i => x i - b)]
  have h (i : ι) : (x i - b)^2 = x i ^ 2 - 2*b*x i + b^2 := by ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.mul_sum]

variable {d : ℕ} {G : Site d → ℝ} {J p : ℝ}

/-- The unscaled ordered product sum, still including the origin. -/
def cross (G : Site d → ℝ) (p : ℝ) (z : Site d) : ℝ :=
  ∑ ef ∈ (directions d).offDiag,
    (G (z - ef.1) - p*G z) * (G (z - ef.2) - p*G z)

private theorem cross_zero (h0 : G 0 = J) (he : ∀ e ∈ directions d, G e = J - 1) :
    cross G p 0 = (2*d : ℝ)*(2*d-1)*((1-p)*J-1)^2 := by
  have h (e : Site d) (hem : e ∈ directions d) : G (0 - e) - p*G 0 = (1-p)*J-1 := by
    have hn : -e ∈ directions d := by
      rcases (mem_directions e).mp hem with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (mem_directions _).mpr (.inr ⟨i, rfl⟩)
      · rw [neg_neg]
        exact (mem_directions _).mpr (.inl ⟨i, rfl⟩)
    rw [zero_sub, he _ hn, h0]
    ring
  unfold cross
  rw [ordered_sum (directions d) (fun e => G (0-e) - p*G 0)]
  have hs := Finset.sum_congr (s₁ := directions d) rfl h
  have hq := Finset.sum_congr (s₁ := directions d) rfl
    (fun e hem => congrArg (fun x : ℝ => x^2) (h e hem))
  rw [hs, hq, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_directions]
  push_cast
  ring

private theorem shifted_squares (hG : Summable (fun z => G z ^ 2)) :
    HasSum (fun z => ∑ e ∈ directions d, G (z-e)^2) ((2*d : ℝ) * ∑' z, G z ^ 2) := by
  have h (e : Site d) : HasSum (fun z => G (z-e)^2) (∑' z, G z ^ 2) :=
    (Equiv.subRight e).hasSum_iff.mpr hG.hasSum
  simpa only [Finset.sum_const, nsmul_eq_mul, card_directions, Nat.cast_mul, Nat.cast_ofNat]
    using hasSum_sum (s := directions d) (f := fun e z => G (z-e)^2)
      (a := fun _ => ∑' z, G z ^ 2) (fun e _ => h e)

/-- Exact sum of the scaled Green envelope after removing the origin. -/
theorem green_pairs_hasSum (p : ℝ) (hG : Summable (fun z => G z ^ 2)) (h0 : G 0 = J)
    (he : ∀ e ∈ directions d, G e = J - 1)
    (hwalk : ∀ z, ∑ e ∈ directions d, G (z-e) = (2*d : ℝ)*(G z - if z = 0 then 1 else 0)) :
    HasSum (fun z => ((1-p)/(1-p^2))^2 * (cross G p z - if z = 0 then cross G p 0 else 0))
      (PercolationIR.pairs (2*d) p J (∑' z, G z ^ 2)) := by
  let n : ℝ := 2*d
  let A := n*(n-1)*(1-p)^2 + n
  let B := (-2*n^2 + 2*p*n*(n-1))*J + n^2
  have hc : HasSum (cross G p) (A * (∑' z, G z ^ 2) - n * (∑' z, G z ^ 2) + B) := by
    refine (((hG.hasSum.mul_left A).sub (shifted_squares hG)).add
      (hasSum_ite_eq (0 : Site d) B)).congr_fun ?_
    intro z
    unfold cross
    rw [ordered_shift (directions d) (fun e => G (z-e)) (p*G z), hwalk, card_directions]
    push_cast
    by_cases hz : z = 0
    · subst z
      simp only [ite_true, h0, A, B, n]
      ring
    · simp only [ite_eq_right hz, A, n]
      ring
  have hr := (hc.sub (hasSum_ite_eq (0 : Site d) (cross G p 0))).mul_left (((1-p)/(1-p^2))^2)
  rw [show PercolationIR.pairs (2*d) p J (∑' z, G z ^ 2) =
      ((1-p)/(1-p^2))^2 * (A * (∑' z, G z ^ 2) - n * (∑' z, G z ^ 2) + B - cross G p 0) by
    rw [cross_zero h0 he, div_pow]
    unfold PercolationIR.pairs A B n
    ring]
  exact hr

/-- For a finite family of nonnegative terms, domination of the total gives
summability of each column before the finite sum is moved outside `tsum`. -/
private theorem sum_tsum_le {ι β : Type*} (s : Finset ι) (f : ι → β → ℝ)
    {g : β → ℝ} {r : ℝ} (hg : HasSum g r) (hf : ∀ z, ∀ i ∈ s, 0 ≤ f i z)
    (hle : ∀ z, ∑ i ∈ s, f i z ≤ g z) : (∑ i ∈ s, ∑' z, f i z) ≤ r := by
  have hs (i : ι) (hi : i ∈ s) : Summable (f i) :=
    Summable.of_nonneg_of_le (fun z => hf z i hi)
      (fun z => (Finset.single_le_sum (hf z) hi).trans (hle z)) hg.summable
  exact hasSum_le hle (hasSum_sum (s := s) (f := f) (a := fun i => ∑' z, f i z)
    (fun i hi => (hs i hi).hasSum)) hg

/-- Equation (eq:pairs). The deleted-site kernel is extended by zero at the
origin. Away from zero its pointwise comparison is a hypothesis. -/
theorem pairs_bound {t : Site d → Site d → ℝ}
    (hG : Summable (fun z => G z ^ 2)) (h0 : G 0 = J)
    (he : ∀ e ∈ directions d, G e = J - 1)
    (hwalk : ∀ z, ∑ e ∈ directions d, G (z-e) = (2*d : ℝ)*(G z - if z = 0 then 1 else 0))
    (ht : ∀ e ∈ directions d, ∀ z, 0 ≤ t e z)
    (ht0 : ∀ e ∈ directions d, t e 0 = 0)
    (hb : ∀ e ∈ directions d, ∀ z, z ≠ 0 →
      t e z ≤ (1-p)/(1-p^2) * (G (z-e) - p*G z)) :
    ∑ ef ∈ (directions d).offDiag, ∑' z, t ef.1 z * t ef.2 z ≤
      PercolationIR.pairs (2*d) p J (∑' z, G z ^ 2) := by
  refine sum_tsum_le (directions d).offDiag (fun ef z => t ef.1 z * t ef.2 z)
    (green_pairs_hasSum p hG h0 he hwalk) ?_ ?_
  · intro z ef hef
    obtain ⟨he₁, he₂, _⟩ := Finset.mem_offDiag.mp hef
    exact mul_nonneg (ht _ he₁ z) (ht _ he₂ z)
  intro z
  by_cases hz : z = 0
  · subst z
    simp only [ite_true, sub_self, mul_zero]
    apply le_of_eq
    refine Finset.sum_eq_zero fun ef hef => ?_
    rw [ht0 _ (Finset.mem_offDiag.mp hef).1, zero_mul]
  rw [ite_eq_right hz, sub_zero, cross, Finset.mul_sum]
  refine Finset.sum_le_sum fun ef hef => ?_
  obtain ⟨he₁, he₂, _⟩ := Finset.mem_offDiag.mp hef
  have h₁ := hb _ he₁ z hz
  have h₂ := hb _ he₂ z hz
  exact (mul_le_mul h₁ h₂ (ht _ he₂ z) ((ht _ he₁ z).trans h₁)).trans_eq (by ring)

end PercolationIR.SeedPairs
