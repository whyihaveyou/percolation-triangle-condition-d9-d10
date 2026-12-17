import PercolationIR.WalkCore

/-! # Simple random walk at the corners of the unit cube -/

namespace PercolationIR.WalkCube
open BoxExhaustion WalkCore

/-- The zero-one vector supported on `S`. -/
def corner {d : ℕ} (S : Finset (Fin d)) : Site d := fun i => if i ∈ S then 1 else 0

theorem corner_sub {d : ℕ} (S : Finset (Fin d)) (i : Fin d) (hi : i ∈ S) :
    corner S - axis i = corner (S.erase i) := by
  funext j
  by_cases hj : j = i <;> simp [corner, axis, hj, hi]

theorem corner_up {d : ℕ} (S : Finset (Fin d)) (i : Fin d) (hi : i ∉ S) :
    corner S + axis i = corner (insert i S) := by
  funext j
  by_cases hj : j = i <;> simp [corner, axis, hj, hi]

variable {d : ℕ}

/-- Reindex the walk recursion by a symmetry sending each positive axis
into the step set. Additivity handles the opposite directions. -/
private theorem invariant (φ : Site d ≃+ Site d) (hφ : ∀ i, φ (axis i) ∈ directions d)
    (k : ℕ) (z : Site d) : walk d k (φ z) = walk d k z := by
  have hdir : (directions d).image φ = directions d := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr ?_)
      (Finset.card_image_of_injective _ φ.injective).symm.le
    intro e he
    rcases (mem_directions _).mp he with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hφ i
    rw [map_neg]
    rcases (mem_directions _).mp (hφ i) with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact (mem_directions _).mpr (.inr ⟨j, congrArg Neg.neg hj⟩)
    · rw [← hj, neg_neg]
      exact (mem_directions _).mpr (.inl ⟨j, rfl⟩)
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

private def permute (σ : Equiv.Perm (Fin d)) : Site d ≃+ Site d where
  toEquiv := Equiv.arrowCongr σ (Equiv.refl ℤ)
  map_add' := by intros; rfl

/-- Extending a bijection of the supports to a coordinate permutation
shows that the walk mass depends only on the number of ones. -/
theorem corner_eq {d : ℕ} (k : ℕ) (S T : Finset (Fin d)) (h : S.card = T.card) :
    walk d k (corner S) = walk d k (corner T) := by
  let b : {j // j ∈ S} ≃ {j // j ∈ T} := Finset.equivOfCardEq h
  let σ := b.extendSubtype
  have hc : permute σ (corner S) = corner T := by
    funext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    change corner S (σ.symm (σ i)) = corner T (σ i)
    rw [σ.symm_apply_apply]
    by_cases hi : i ∈ S
    · have ht : σ i ∈ T := b.extendSubtype_mem i hi
      simp [corner, hi, ht]
    · have ht : σ i ∉ T := b.extendSubtype_not_mem i hi
      simp [corner, hi, ht]
  rw [← hc]
  refine (invariant (permute σ) ?_ k (corner S)).symm
  intro i
  refine (mem_directions _).mpr (.inl ⟨σ i, ?_⟩)
  funext j
  change axis (σ i) j = axis i (σ.symm j)
  simp only [axis, Equiv.symm_apply_eq]

/-- Change the sign in coordinate `i` only. -/
private def reflect (i : Fin d) : Site d ≃+ Site d :=
  AddEquiv.piCongrRight (Ms := fun _ : Fin d => ℤ) (Ns := fun _ => ℤ)
    (fun j => if j = i then AddEquiv.neg ℤ else AddEquiv.refl ℤ)

private theorem reflect_apply (i : Fin d) (x : Site d) (j : Fin d) :
    reflect i x j = if j = i then -x j else x j := by
  change (if j = i then AddEquiv.neg ℤ else AddEquiv.refl ℤ) (x j) = _
  split <;> rfl

/-- If the i-th coordinate is zero, the negative step and the positive
step have equal mass by reflection in that coordinate. -/
theorem corner_add {d : ℕ} (k : ℕ) (S : Finset (Fin d)) (i : Fin d) (hi : i ∉ S) :
    walk d k (corner S - axis i) = walk d k (corner (insert i S)) := by
  have hc : reflect i (corner S - axis i) = corner (insert i S) := by
    funext j
    by_cases hj : j = i <;> simp [reflect_apply, corner, axis, hj, hi]
  rw [← hc]
  refine (invariant (reflect i) ?_ k _).symm
  intro j
  by_cases hj : j = i
  · subst j
    refine (mem_directions _).mpr (.inr ⟨i, ?_⟩)
    funext l
    by_cases hl : l = i <;> simp [reflect_apply, axis, hl]
  · refine (mem_directions _).mpr (.inl ⟨j, ?_⟩)
    funext l
    by_cases hl : l = i <;> simp [reflect_apply, axis, hl, Ne.symm hj]

end PercolationIR.WalkCube
