import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A finite source and a contracting weighted sum of translates imply summability.
The proof uses only finite sets, so no countability assumption is needed. -/
namespace PercolationIR.ExitCriterion

variable {G ι : Type*} [AddCommGroup G] {t : G → ℝ} {S : Finset G}
  {E : Finset ι} {w : ι → ℝ} {b : ι → G}

/-- Uniform bound on arbitrary finite sums, retaining the actual source mass. -/
theorem sum_le (ht : ∀ x, 0 ≤ t x) (ht1 : ∀ x, t x ≤ 1)
    (hw : ∀ e ∈ E, 0 ≤ w e) (hq : ∑ e ∈ E, w e < 1)
    (hexit : ∀ x ∉ S, t x ≤ ∑ e ∈ E, w e * t (x - b e)) (F : Finset G) :
    ∑ x ∈ F, t x ≤ (∑ x ∈ S, t x) / (1 - ∑ e ∈ E, w e) := by
  classical
  -- Only take the supremum at fixed cardinality bound, before knowing summability.
  let V : Set ℝ := {s | ∃ A : Finset G, A.card ≤ F.card ∧ ∑ x ∈ A, t x = s}
  have hF : (∑ x ∈ F, t x) ∈ V := ⟨F, le_rfl, rfl⟩
  have hb : BddAbove V := by
    refine ⟨(F.card : ℝ), ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    calc
      ∑ x ∈ A, t x ≤ ∑ _x ∈ A, (1 : ℝ) := Finset.sum_le_sum fun x _ => ht1 x
      _ = (A.card : ℝ) := by simp
      _ ≤ (F.card : ℝ) := Nat.cast_le.mpr hA
  have hsup : sSup V ≤ (∑ x ∈ S, t x) + (∑ e ∈ E, w e) * sSup V := by
    refine csSup_le ⟨_, hF⟩ ?_
    rintro _ ⟨A, hA, rfl⟩
    have shift (e : ι) : ∑ x ∈ A, t (x - b e) ≤ sSup V := by
      apply le_csSup hb
      refine ⟨A.map (Equiv.subRight (b e)).toEmbedding, ?_, ?_⟩
      · rwa [Finset.card_map]
      · exact Finset.sum_map _ _ t
    have source : (∑ x ∈ A, if x ∈ S then t x else 0) ≤ ∑ x ∈ S, t x := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hx => (Finset.mem_filter.mp hx).2) (fun x _ _ => ht x)
    calc
      ∑ x ∈ A, t x ≤ ∑ x ∈ A, ((if x ∈ S then t x else 0) +
          ∑ e ∈ E, w e * t (x - b e)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ S
        · rw [ite_eq_left hx]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun e he =>
            mul_nonneg (hw e he) (ht _))
        · simpa only [ite_eq_right hx, zero_add] using hexit x hx
      _ ≤ (∑ x ∈ S, t x) + (∑ e ∈ E, w e) * sSup V := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_mul]
        refine add_le_add source (Finset.sum_le_sum fun e he => ?_)
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (shift e) (hw e he)
  refine (le_csSup hb hF).trans ((le_div_iff₀ (sub_pos.mpr hq)).mpr ?_)
  rw [mul_sub, mul_one, mul_comm (sSup V), sub_le_iff_le_add]
  exact hsup

/-- The exit criterion for a nonnegative kernel bounded by one. -/
theorem summable (ht : ∀ x, 0 ≤ t x) (ht1 : ∀ x, t x ≤ 1)
    (hw : ∀ e ∈ E, 0 ≤ w e) (hq : ∑ e ∈ E, w e < 1)
    (hexit : ∀ x ∉ S, t x ≤ ∑ e ∈ E, w e * t (x - b e)) : Summable t :=
  summable_of_sum_le ht (sum_le ht ht1 hw hq hexit)

/-- Quantitative bound on the total mass. -/
theorem tsum_le (ht : ∀ x, 0 ≤ t x) (ht1 : ∀ x, t x ≤ 1)
    (hw : ∀ e ∈ E, 0 ≤ w e) (hq : ∑ e ∈ E, w e < 1)
    (hexit : ∀ x ∉ S, t x ≤ ∑ e ∈ E, w e * t (x - b e)) :
    ∑' x, t x ≤ (∑ x ∈ S, t x) / (1 - ∑ e ∈ E, w e) :=
  Real.tsum_le_of_sum_le ht (sum_le ht ht1 hw hq hexit)

end PercolationIR.ExitCriterion
