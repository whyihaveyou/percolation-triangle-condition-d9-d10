import PercolationIR.BoxExhaustion

/-! # A discrete maximum principle for functions vanishing at infinity

A positive superlevel set is finite. Among the global maximizers, choose
one of maximal height. Equality in the local inequality forces the same
value at a neighbour of strictly greater height. On the lattice the height
is coordinate `i` and the forward step is `axis i`.
-/

open Filter Topology
namespace PercolationIR.SeedMaximum
open BoxExhaustion

variable {X : Type*}

section Limits
variable {f g : X → ℝ}

theorem cofinite_sub (hf : Tendsto f cofinite (𝓝 0)) (hg : Tendsto g cofinite (𝓝 0)) :
    Tendsto (fun x => f x - g x) cofinite (𝓝 0) := by
  simpa only [sub_zero] using hf.sub hg

theorem cofinite_const_mul (c : ℝ) (hf : Tendsto f cofinite (𝓝 0)) :
    Tendsto (fun x => c * f x) cofinite (𝓝 0) := by
  simpa only [mul_zero] using hf.const_mul c

theorem cofinite_mul_const (c : ℝ) (hf : Tendsto f cofinite (𝓝 0)) :
    Tendsto (fun x => f x * c) cofinite (𝓝 0) := by
  simpa only [zero_mul] using hf.mul_const c

theorem cofinite_sub_const_mul (c : ℝ) (hf : Tendsto f cofinite (𝓝 0))
    (hg : Tendsto g cofinite (𝓝 0)) :
    Tendsto (fun x => f x - c * g x) cofinite (𝓝 0) :=
  cofinite_sub hf (cofinite_const_mul c hg)

end Limits

/-- Break ties among all global maximizers by maximizing the given height.
Only a single positive value is required to obtain the finite search set. -/
theorem exists_positive_max (height : X → ℤ) {f : X → ℝ}
    (hf : Tendsto f cofinite (𝓝 0)) {x : X} (hx : 0 < f x) :
    ∃ z, 0 < f z ∧ (∀ y, f y ≤ f z) ∧ (∀ y, f y = f z → height y ≤ height z) := by
  classical
  have hs : {y | f x ≤ f y}.Finite := by
    simpa only [Set.compl_ofPred, not_lt] using
      ((mem_cofinite (s := {y | f y < f x})).mp (hf.eventually (gt_mem_nhds hx)))
  let S := hs.toFinset
  have hS (y : X) : y ∈ S ↔ f x ≤ f y := hs.mem_toFinset
  obtain ⟨m, hm, hmax⟩ := S.exists_max_image f ⟨x, (hS x).mpr le_rfl⟩
  have hxm := (hS m).mp hm
  obtain ⟨z, hz, htop⟩ := (S.filter fun y => f y = f m).exists_max_image height
    ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
  have hzm := (Finset.mem_filter.mp hz).2
  refine ⟨z, hx.trans_le (hxm.trans_eq hzm.symm), ?_, ?_⟩
  · intro y
    rw [hzm]
    rcases le_total (f x) (f y) with hy | hy
    · exact hmax y ((hS y).mpr hy)
    · exact hy.trans hxm
  · intro y hy
    have hym := hy.trans hzm
    exact htop y (Finset.mem_filter.mpr ⟨(hS y).mpr (hxm.trans_eq hym.symm), hym⟩)

/-- At a positive maximum both the coefficient bound and every summand
bound are equalities. There is no division by the number of neighbours. -/
theorem equality_at_max {f : X → ℝ} {z : X} {S : Finset X} {a : ℝ}
    (hz : 0 < f z) (hm : ∀ y ∈ S, f y ≤ f z) (ha : (S.card : ℝ) ≤ a)
    (hs : a * f z ≤ ∑ y ∈ S, f y) :
    a = (S.card : ℝ) ∧ ∀ y ∈ S, f y = f z := by
  have hsum : (∑ y ∈ S, f y) ≤ ∑ _y ∈ S, f z := Finset.sum_le_sum hm
  have hc : (∑ _y ∈ S, f z) = (S.card : ℝ) * f z := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have he := le_antisymm (le_of_mul_le_mul_right ((hs.trans hsum).trans_eq hc) hz) ha
  refine ⟨he, (Finset.sum_eq_sum_iff_of_le hm).mp (le_antisymm hsum ?_)⟩
  rw [hc, ← he]
  exact hs

/-- A height-increasing neighbour is needed only in the equality case. -/
theorem nonpos_of_higher_neighbor (height : X → ℤ) (N : X → Finset X) (A f : X → ℝ)
    (hf : Tendsto f cofinite (𝓝 0))
    (h : ∀ z, 0 < f z → (N z).card ≤ A z ∧ A z * f z ≤ ∑ y ∈ N z, f y ∧
      (A z = (N z).card → ∃ y ∈ N z, height z < height y)) :
    ∀ z, f z ≤ 0 := by
  intro x
  by_contra! hx
  obtain ⟨z, hz, hm, htop⟩ := exists_positive_max height hf hx
  obtain ⟨ha, hs, hstep⟩ := h z hz
  obtain ⟨he, hall⟩ := equality_at_max hz (fun y _ => hm y) ha hs
  obtain ⟨y, hy, hgt⟩ := hstep he
  exact (not_lt_of_ge (htop y (hall y hy))) hgt

/-- Lattice maximum principle with the nearest-neighbour and positive
coefficient hypotheses in the application. The proof only needs the degree
bound, the local inequality and the forward step in the equality case. -/
theorem maximum_principle {d : ℕ} (i : Fin d) (N : Site d → Finset (Site d))
    (A f : Site d → ℝ) (_hadj : ∀ z, ∀ y ∈ N z, (lattice d).Adj z y)
    (hf : Tendsto f cofinite (𝓝 0))
    (h : ∀ z, 0 < f z → (N z).card ≤ A z ∧ 0 < A z ∧ A z * f z ≤ ∑ y ∈ N z, f y ∧
      (A z = (N z).card → z + axis i ∈ N z)) :
    ∀ z, f z ≤ 0 := by
  apply nonpos_of_higher_neighbor (fun z => z i) N A f hf
  intro z hz
  obtain ⟨ha, _, hs, hstep⟩ := h z hz
  refine ⟨ha, hs, fun he => ⟨z + axis i, hstep he, ?_⟩⟩
  simp [axis]

end PercolationIR.SeedMaximum
