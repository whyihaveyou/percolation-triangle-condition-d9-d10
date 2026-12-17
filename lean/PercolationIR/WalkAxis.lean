import PercolationIR.WalkCore

/-! # Symmetry of the lattice walk and its one-step return formula -/

namespace PercolationIR.WalkAxis
open BoxExhaustion WalkCore

variable {d : ℕ}

/-- Reindexing the step sum by an additive symmetry of the directions
preserves the walk at every time. -/
theorem walk_invariant (φ : Site d ≃+ Site d) (hφ : ∀ e ∈ directions d, φ e ∈ directions d)
    (k : ℕ) (z : Site d) : walk d k (φ z) = walk d k z := by
  have hdir : (directions d).image φ = directions d :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hφ)
      (Finset.card_image_of_injective _ φ.injective).symm.le
  induction k generalizing z with
  | zero => simp only [walk, map_eq_zero_iff φ φ.injective]
  | succ k ih =>
    rw [walk, walk]
    congr 1
    calc
      _ = ∑ e ∈ (directions d).image φ, walk d k (φ z - e) := by rw [hdir]
      _ = _ := by
        rw [Finset.sum_image φ.injective.injOn]
        exact Finset.sum_congr rfl fun e _ => by rw [← map_sub, ih]

/-- Central reflection exchanges positive and negative steps. -/
theorem walk_neg (k : ℕ) (z : Site d) : walk d k (-z) = walk d k z := by
  refine walk_invariant (AddEquiv.neg (Site d)) ?_ k z
  intro e he
  change -e ∈ directions d
  rcases (mem_directions _).mp he with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact (mem_directions _).mpr (.inr ⟨i, rfl⟩)
  · rw [neg_neg]
    exact (mem_directions _).mpr (.inl ⟨i, rfl⟩)

private def permute (σ : Equiv.Perm (Fin d)) : Site d ≃+ Site d where
  toEquiv := Equiv.arrowCongr σ (Equiv.refl ℤ)
  map_add' := by intros; rfl

private theorem permute_axis (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    permute σ (axis i) = axis (σ i) := by
  funext j
  change axis i (σ.symm j) = axis (σ i) j
  simp only [axis, Equiv.symm_apply_eq]

/-- Permuting any coordinates preserves the walk, at arbitrary sites. -/
theorem walk_permute (σ : Equiv.Perm (Fin d)) (k : ℕ) (z : Site d) :
    walk d k (fun j => z (σ.symm j)) = walk d k z := by
  refine walk_invariant (permute σ) ?_ k z
  intro e he
  rcases (mem_directions _).mp he with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact (mem_directions _).mpr (.inl ⟨σ i, (permute_axis σ i).symm⟩)
  · rw [map_neg, permute_axis]
    exact (mem_directions _).mpr (.inr ⟨_, rfl⟩)

theorem walk_axis_eq (k : ℕ) (i j : Fin d) : walk d k (axis i) = walk d k (axis j) := by
  have h : walk d k (permute (Equiv.swap i j) (axis i)) = walk d k (axis i) :=
    walk_permute (Equiv.swap i j) k (axis i)
  rw [permute_axis, Equiv.swap_apply_left] at h
  exact h.symm

/-- All `2d` neighbours have the same mass at fixed time. -/
theorem neighbor_eq (k : ℕ) {e f : Site d} (he : e ∈ directions d) (hf : f ∈ directions d) :
    walk d k e = walk d k f := by
  rcases (mem_directions _).mp he with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases (mem_directions _).mp hf with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simpa only [walk_neg] using walk_axis_eq k i j

/-- The return probability at time `k+1` is the common neighbour mass at time `k`. -/
theorem neighbor {d : ℕ} (k : ℕ) {e : Site d} (he : e ∈ directions d) :
    walk d k e = walk d (k+1) 0 := by
  have hd : 2 * (d : ℝ) ≠ 0 := by
    have hc : ((directions d).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨e, he⟩).ne'
    simpa only [card_directions, Nat.cast_mul, Nat.cast_ofNat] using hc
  have hs : (∑ f ∈ directions d, walk d k (0 - f)) = ∑ _f ∈ directions d, walk d k e := by
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [zero_sub, walk_neg, neighbor_eq k hf he]
  conv_rhs => rw [walk]
  rw [hs, Finset.sum_const, nsmul_eq_mul, card_directions, Nat.cast_mul,
    Nat.cast_ofNat, mul_div_cancel_left₀ _ hd]

end PercolationIR.WalkAxis
