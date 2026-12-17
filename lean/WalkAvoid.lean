import PercolationIR.StartStrict
import PercolationIR.SeedBypass

/-! # Non-backtracking spatial prefix bound

The state `(a,x)` forbids the immediate step from `x` back to `a`. At the
root use `(0,0)`, since the lattice has no loops. Deleting the starting star
at each probability step enforces the forbidden step in the next state.
Only the deterministic upper bound forgets earlier deletions.
-/

noncomputable section
open SimpleGraph MeasureTheory
namespace PercolationIR.WalkAvoid
open BoxExhaustion SeedComparison KernelLimit LatticeApplication

variable {d : ℕ} {p : unitInterval} {P : ℝ} {k : ℕ}

/-- Sum the endpoint observable `f` over all `j`-step continuations from `x`
with predecessor `a`. The previous vertex need not be adjacent to `x`. -/
def avoid : ℕ → Site d → Site d → (Site d → ℝ) → ℝ
  | 0, _, x, f => f x
  | j + 1, a, x, f => ∑ y ∈ (near x).erase a, avoid j x y f

/-- Non-backtracking walk counts from the origin, with multiplicity. -/
def B (d j : ℕ) (z : Site d) : ℝ :=
  avoid j 0 0 (fun x => if x = z then 1 else 0)

/-- Short positive lengths `1,...,k-1`. -/
def W (d : ℕ) (P : ℝ) (k : ℕ) (t : Site d) : ℝ :=
  ∑ j ∈ Finset.range (k - 1), P ^ (j + 1) * B d (j + 1) t

/-- The full length `k` prefix, including a possible zero-length remainder. -/
def T (d : ℕ) (P : ℝ) (k : ℕ) (z : Site d) : ℝ := P ^ k * B d k z

/-- The endpoint expansion is an actual sum for any terminal observable. -/
theorem avoid_hasSum (j : ℕ) (a x : Site d) (f : Site d → ℝ) :
    HasSum (fun z => avoid j a x (fun y => if y = z then 1 else 0) * f z)
      (avoid j a x f) := by
  induction j generalizing a x with
  | zero =>
    refine (hasSum_ite_eq x (f x)).congr_fun fun z => ?_
    by_cases h : x = z <;> simp [avoid, h, eq_comm]
  | succ j ih =>
    have hs := hasSum_sum (s := (near x).erase a)
      (f := fun y z => avoid j x y (fun v => if v = z then 1 else 0) * f z)
      (a := fun y => avoid j x y f) (fun y _ => ih x y)
    refine hs.congr_fun fun z => ?_
    rw [avoid, Finset.sum_mul]

/-- No summability assumption on `f` is needed for the terminal convolution. -/
theorem tail_hasSum (P : ℝ) (k : ℕ) (f : Site d → ℝ) (t : Site d) :
    HasSum (fun z => T d P k z * f (t - z))
      (P ^ k * avoid k 0 0 (fun z => f (t - z))) := by
  refine ((avoid_hasSum k 0 0 (fun z => f (t - z))).mul_left (P ^ k)).congr_fun fun z => ?_
  rw [T, B, mul_assoc]

/-- Include the zero-length term internally so that each subproblem has the
same form, even when the starting point is already the target. -/
private def bound (p : unitInterval) (P : ℝ) (t : Site d) (k : ℕ) (a x : Site d) : ℝ :=
  (∑ j ∈ Finset.range k, P ^ j * avoid j a x (fun y => if y = t then 1 else 0)) +
    P ^ k * avoid k a x (fun y => realKernel d p (t - y))

private theorem bound_succ (p : unitInterval) (P : ℝ) (t : Site d) (k : ℕ) (a x : Site d) :
    bound p P t (k + 1) a x = (if x = t then 1 else 0) +
      P * ∑ y ∈ (near x).erase a, bound p P t k x y := by
  unfold bound
  rw [Finset.sum_range_succ', Finset.sum_add_distrib, Finset.sum_comm (s := (near x).erase a),
    mul_add]
  simp only [avoid, pow_zero, one_mul, pow_succ', mul_assoc, Finset.mul_sum]
  rw [add_comm _ (if x = t then 1 else (0 : ℝ)), add_assoc]

private theorem bound_root (p : unitInterval) (P : ℝ) (hk : 0 < k) (t : Site d) :
    bound p P t k 0 0 = (if t = 0 then 1 else 0) +
      (W d P k t + ∑' z, T d P k z * realKernel d p (t - z)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [bound, (tail_hasSum P (j + 1) (realKernel d p) t).tsum_eq,
    Finset.sum_range_succ', W, Nat.succ_sub_one, pow_zero, one_mul, avoid.eq_1]
  unfold B
  have hi : (if 0 = t then (1 : ℝ) else 0) = (if t = 0 then 1 else 0) := by simp [eq_comm]
  rw [hi, add_comm _ (if t = 0 then 1 else (0 : ℝ)), add_assoc]

/-- An arbitrary subgraph is allowed. An absent edge to the predecessor is
preserved in the next state by deleting the whole current star. -/
private theorem fullTau_le_bound (hp : (p : ℝ) ≤ P) (t : Site d) (k : ℕ)
    {G : SimpleGraph (Site d)} (hG : G ≤ lattice d) (a x : Site d) (ha : ¬ G.Adj x a) :
    fullTau G p x t ≤ bound p P t k a x := by
  induction k generalizing G a x with
  | zero =>
    simp only [bound, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul,
      avoid, realKernel_eq]
    rw [← fullTau_eq_kernel lattice_adj p t x, fullTau_comm (lattice d) p t x]
    exact fullTau_le_of_injective (H := G) (J := lattice d) p id Function.injective_id
      (fun _ _ h => hG h) x t
  | succ k ih =>
    let N := (near x).erase a
    have hN (y : Site d) (hy : G.Adj x y) : y ∈ N := by
      refine Finset.mem_erase.mpr ⟨?_, (near_mem x y).mpr (hG hy)⟩
      exact fun he => ha (he ▸ hy)
    have hstep (y : Site d) : fullTau (G.deleteIncidenceSet x) p y t ≤ bound p P t k x y :=
      ih ((G.deleteIncidenceSet_le x).trans hG) x y (fun h => (deleteIncidenceSet_adj.mp h).2.2 rfl)
    have hn : 0 ≤ ∑ y ∈ N, fullTau (G.deleteIncidenceSet x) p y t :=
      Finset.sum_nonneg fun _ _ => measureReal_nonneg
    have hs : (p : ℝ) * (∑ y ∈ N, fullTau (G.deleteIncidenceSet x) p y t) ≤
        P * ∑ y ∈ N, bound p P t k x y :=
      mul_le_mul hp (Finset.sum_le_sum fun y _ => hstep y) hn (p.property.1.trans hp)
    rw [bound_succ]
    by_cases h : x = t
    · subst x
      rw [ite_eq_left rfl, fullTau_self]
      exact le_add_of_nonneg_right ((mul_nonneg p.property.1 hn).trans hs)
    · rw [ite_eq_right h, zero_add]
      exact (StartStrict.fullTau_le_deleted G p h N hN).trans hs

/-- Spatial prefix inequality, valid without an infrared or susceptibility bound. -/
theorem prefix_bound (hk : 0 < k) (hp : (p : ℝ) ≤ P) (t : Site d) :
    0 ≤ realKernel d p t - (if t = 0 then 1 else 0) ∧
    realKernel d p t - (if t = 0 then 1 else 0) ≤
      W d P k t + ∑' z, T d P k z * realKernel d p (t - z) := by
  constructor
  · by_cases ht : t = 0
    · rw [ite_eq_left ht, ht, realKernel_eq, kernel, fullTau_self, sub_self]
    · rw [ite_eq_right ht, sub_zero]
      exact realKernel_nonneg d p t
  · have h := fullTau_le_bound hp t k (G := lattice d) le_rfl 0 0 (fun h => h.ne rfl)
    rw [bound_root p P hk t] at h
    apply sub_le_iff_le_add'.mpr
    exact (congrFun (realKernel_eq d p) t).le.trans h

/-- At a neighbouring target the removed first branch carries at least `P`.
For `k = 1` this mass belongs to the terminal convolution. -/
private theorem direct_branch (hk : 0 < k) (hp : (p : ℝ) ≤ P) {e : Site d}
    (he : (lattice d).Adj 0 e) :
    bound p P e k e 0 + P ≤ bound p P e k 0 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hself : 1 ≤ bound p P e j 0 e := by
    have h := fullTau_le_bound hp e j ((lattice d).deleteIncidenceSet_le 0) 0 e
      (fun h => (deleteIncidenceSet_adj.mp h).2.2 rfl)
    rwa [fullTau_self] at h
  have hn : (0 : Site d) ∉ near 0 := fun h => ((near_mem 0 0).mp h).ne rfl
  have hm : e ∈ near 0 := (near_mem 0 e).mpr he
  rw [bound_succ, bound_succ, Finset.erase_eq_of_notMem hn, ← Finset.sum_erase_add _ _ hm,
    mul_add, add_assoc]
  exact add_le_add le_rfl (add_le_add le_rfl (le_mul_of_one_le_right (p.property.1.trans hp) hself))

/-- The connection in the graph with the direct bond removed satisfies the
same prefix estimate with `P` subtracted, even when `p < P`. -/
theorem bypass_le (hk : 0 < k) (hp : (p : ℝ) ≤ P) {e : Site d} (he : e ∈ directions d) :
    fullTau ((lattice d).deleteEdges {s(0,e)}) p 0 e ≤
      W d P k e + (∑' z, T d P k z * realKernel d p (e - z)) - P := by
  have ha : (lattice d).Adj 0 e := by rwa [lattice_adj, sub_zero]
  let G := (lattice d).deleteEdges {s(0,e)}
  have hG : G ≤ lattice d := deleteEdges_le _
  have hmiss : ¬ G.Adj 0 e := fun h => (deleteEdges_adj.mp h).2 (Set.mem_singleton _)
  have h := fullTau_le_bound hp e k hG e 0 hmiss
  have hdir := direct_branch hk hp ha
  rw [bound_root p P hk e, ite_eq_right ha.ne.symm, zero_add] at hdir
  exact le_sub_iff_add_le.mpr ((add_le_add h le_rfl).trans hdir)

/-- Given any upper bound `M` for the spatial majorant at `e`, restore the
independent direct bond to obtain the improved neighbour estimate. -/
theorem neighbour_le (hk : 0 < k) (hp : (p : ℝ) ≤ P) (hP : P ≤ 1)
    {e : Site d} (he : e ∈ directions d) {M : ℝ}
    (hM : W d P k e + (∑' z, T d P k z * realKernel d p (e - z)) ≤ M) :
    realKernel d p e ≤ P + (1 - P) * (M - P) := by
  have ha : (lattice d).Adj 0 e := by rwa [lattice_adj, sub_zero]
  let b := fullTau ((lattice d).deleteEdges {s(0,e)}) p 0 e
  have hb : b ≤ M - P := (bypass_le hk hp he).trans (sub_le_sub hM le_rfl)
  have hb1 : b ≤ 1 := measureReal_le_one
  rw [realKernel_eq, kernel, SeedBypass.fullTau_adj_bypass _ p ha]
  calc
    (p : ℝ) + (1 - (p : ℝ)) * b ≤ P + (1 - P) * b := by
      linarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hb1)]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hP))

/-! ## Spatial recurrence for the non-backtracking polynomials -/

theorem avoid_nonneg (j : ℕ) (a x : Site d) {f : Site d → ℝ} (hf : ∀ y, 0 ≤ f y) :
    0 ≤ avoid j a x f := by
  induction j generalizing a x with
  | zero => exact hf x
  | succ j ih =>
    rw [avoid]
    exact Finset.sum_nonneg fun y _ => ih x y

theorem B_nonneg (j : ℕ) (z : Site d) : 0 ≤ B d j z :=
  avoid_nonneg j 0 0 (fun _ => by split <;> norm_num)

theorem W_nonneg (hP : 0 ≤ P) (k : ℕ) (t : Site d) : 0 ≤ W d P k t :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hP _) (B_nonneg _ _)

theorem T_nonneg (hP : 0 ≤ P) (k : ℕ) (t : Site d) : 0 ≤ T d P k t :=
  mul_nonneg (pow_nonneg hP _) (B_nonneg _ _)

private theorem near_zero (d : ℕ) : near (0 : Site d) = directions d := by
  ext y
  rw [near_mem, lattice_adj, sub_zero]

private theorem avoid_full (j : ℕ) (x : Site d) (f : Site d → ℝ) :
    avoid (j + 1) x x f = ∑ y ∈ near x, avoid j x y f := by
  have h : x ∉ near x := fun h => ((near_mem x x).mp h).ne rfl
  rw [avoid, Finset.erase_eq_of_notMem h]

private theorem avoid_erase (j : ℕ) {a x : Site d} (ha : a ∈ near x) (f : Site d → ℝ) :
    avoid (j + 1) a x f = avoid (j + 1) x x f - avoid j x a f := by
  rw [avoid_full, avoid, Finset.sum_erase_eq_sub ha]

private theorem avoid_translate (j : ℕ) (a x t c : Site d) :
    avoid j (a + c) (x + c) (fun y => if y = t + c then 1 else 0) =
      avoid j a x (fun y => if y = t then 1 else 0) := by
  induction j generalizing a x with
  | zero => simp [avoid]
  | succ j ih =>
    have hm (y : Site d) : y + c ∈ (near (x + c)).erase (a + c) ↔ y ∈ (near x).erase a := by
      simp only [Finset.mem_erase, near_mem, lattice_adj, ne_eq, add_left_inj,
        show y + c - (x + c) = y - x by abel]
    rw [avoid, avoid]
    symm
    refine Finset.sum_bij (fun y _ => y + c) (fun y hy => (hm y).mpr hy)
      (fun _ _ _ _ h => add_right_cancel h) ?_ (fun y _ => (ih x y).symm)
    intro z hz
    exact ⟨z - c, (hm _).mp (by rwa [sub_add_cancel]), sub_add_cancel z c⟩

/-- After a two-step reversal, the remaining walk has `2d` choices of the
excluded neighbour if empty and `2d-1` choices if its first step is fixed. -/
private theorem return_sum (j : ℕ) (x : Site d) (f : Site d → ℝ) :
    (∑ y ∈ near x, avoid j y x f) =
      (if j = 0 then 2 * (d : ℝ) else 2 * (d : ℝ) - 1) * avoid j x x f := by
  cases j with
  | zero => simp [avoid, card_near]
  | succ j =>
    have he : (∑ y ∈ near x, avoid (j + 1) y x f) =
        ∑ y ∈ near x, (avoid (j + 1) x x f - avoid j x y f) :=
      Finset.sum_congr rfl (fun _ hy => avoid_erase j hy f)
    rw [he, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← avoid_full,
      card_near, Nat.cast_mul, Nat.cast_ofNat, ite_eq_right (Nat.succ_ne_zero j)]
    ring

theorem B_zero (t : Site d) : B d 0 t = if t = 0 then 1 else 0 := by
  simp [B, avoid, eq_comm]

theorem B_one (t : Site d) : B d 1 t = if t ∈ directions d then 1 else 0 := by
  rw [B, avoid_full, near_zero]
  simp only [avoid, Finset.sum_ite_eq']

/-- The coefficient at length two is `2d`, and at every later length `2d-1`.
This is the spatial recurrence before taking Fourier transforms. -/
theorem B_recurrence (j : ℕ) (t : Site d) :
    B d (j + 2) t = (∑ e ∈ directions d, B d (j + 1) (t - e)) -
      (if j = 0 then 2 * (d : ℝ) else 2 * (d : ℝ) - 1) * B d j t := by
  let f (y : Site d) : ℝ := if y = t then 1 else 0
  have ht (e : Site d) : avoid (j + 1) e e f = B d (j + 1) (t - e) := by
    simpa only [zero_add, sub_add_cancel, f, B] using
      avoid_translate (j + 1) 0 0 (t - e) e
  change avoid (j + 2) 0 0 f = _ - _ * avoid j 0 0 f
  rw [avoid_full, ← return_sum, ← near_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  have hr : (0 : Site d) ∈ near e := (near_mem e 0).mpr ((near_mem 0 e).mp he).symm
  rw [avoid_erase j hr, ht]

/-! ## Finite support of the spatial kernels -/

private theorem finite_avoid (j : ℕ) (a x : Site d) :
    (Function.support (fun z => avoid j a x (fun y => if y = z then 1 else 0))).Finite := by
  induction j generalizing a x with
  | zero =>
    refine (Set.finite_singleton x).subset fun z hz => ?_
    by_contra h
    exact hz (ite_eq_right (Ne.symm (show z ≠ x from h)))
  | succ j ih =>
    let S := (near x).erase a
    let f (y z : Site d) := avoid j x y (fun v => if v = z then 1 else 0)
    exact (S.finite_toSet.biUnion fun y _ => ih x y).subset (S.support_sum f)

theorem B_finite (d j : ℕ) : (Function.support (B d j)).Finite :=
  finite_avoid j 0 0

theorem T_finite (d : ℕ) (P : ℝ) (k : ℕ) : (Function.support (T d P k)).Finite :=
  (B_finite d k).subset (Function.support_mul_subset_right (fun _ => P ^ k) (B d k))

theorem W_finite (d : ℕ) (P : ℝ) (k : ℕ) : (Function.support (W d P k)).Finite := by
  let S := Finset.range (k - 1)
  exact (S.finite_toSet.biUnion fun j _ => T_finite d P (j + 1)).subset
    (S.support_sum (fun j => T d P (j + 1)))

end PercolationIR.WalkAvoid
