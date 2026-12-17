import PercolationIR.WalkCore

/-! Reduction of the simple random walk recursion by grouping coordinate directions. -/
namespace PercolationIR.WalkReduce
open BoxExhaustion WalkCore

/-- Pair the positive and negative steps on each coordinate axis. -/
private theorem sum_axes {d : ℕ} (f : Site d → ℝ) :
    ∑ e ∈ directions d, f e = ∑ i : Fin d, (f (axis i) + f (-axis i)) := by
  have hp : Function.Injective (axis (d := d)) := by
    intro i j h
    by_contra hij
    simpa [axis, hij] using congrFun h i
  have hn : Function.Injective (fun i : Fin d => -axis i) :=
    fun _ _ h => hp (neg_injective h)
  have hd : Disjoint (Finset.univ.image (axis (d := d)))
      (Finset.univ.image (fun i : Fin d => -axis i)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp hy
    have he := congrFun h i
    by_cases hij : i = j <;> norm_num [axis, hij] at he
  rw [directions, Finset.sum_union hd, Finset.sum_image hp.injOn,
    Finset.sum_image hn.injOn, Finset.sum_add_distrib]

/-- On `S` eliminate the forward step by the difference identity. Off `S`
both steps have the same value. No division by the dimension occurs at `d = 0`. -/
theorem reduce {d : ℕ} (k : ℕ) (S : Finset (Fin d)) (z : Site d) (lo hi : ℝ)
    (ha : ∀ i ∈ S, walk d k (z - axis i) = lo)
    (hb : ∀ i ∉ S, walk d k (z - axis i) = hi)
    (hc : ∀ i ∉ S, walk d k (z + axis i) = hi)
    (hf : ∀ i ∈ S, 2*(d:ℝ)*walk d (k+1) z =
      ((k:ℝ)+1)*(walk d k (z-axis i)-walk d k (z+axis i))) :
    (d:ℝ) * ((k:ℝ)+1+S.card) * walk d (k+1) z =
      ((k:ℝ)+1)*(((d:ℝ)-S.card)*hi+S.card*lo) := by
  have hcard : S.card ≤ d := by simpa using S.card_le_univ
  by_cases hd : d = 0
  · have hs := Nat.eq_zero_of_le_zero (hcard.trans hd.le)
    simp [hd, hs]
  let F := fun i : Fin d => ((k:ℝ)+1) * (walk d k (z - axis i) + walk d k (z + axis i))
  have hsum : ((k:ℝ)+1) * (2*(d:ℝ)*walk d (k+1) z) = ∑ i, F i := by
    have hne : 2 * (d:ℝ) ≠ 0 := by positivity
    rw [walk.eq_2, mul_div_cancel₀ _ hne, sum_axes]
    simp only [sub_neg_eq_add, Finset.mul_sum, F]
  have hs : ∑ i ∈ S, F i = ∑ _i ∈ S, (2*((k:ℝ)+1)*lo - 2*(d:ℝ)*walk d (k+1) z) := by
    refine Finset.sum_congr rfl fun i hiS => ?_
    dsimp only [F]
    rw [hf i hiS, ha i hiS]
    ring
  have ht : ∑ i ∈ Sᶜ, F i = ∑ _i ∈ Sᶜ, ((k:ℝ)+1)*(hi+hi) := by
    refine Finset.sum_congr rfl fun i hiS => ?_
    have h := Finset.mem_compl.mp hiS
    dsimp only [F]
    rw [hb i h, hc i h]
  rw [← Finset.sum_add_sum_compl S F, hs, ht, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin, Nat.cast_sub hcard] at hsum
  linarith only [hsum]

end PercolationIR.WalkReduce
