import PercolationIR.KernelLimit
import PercolationIR.BernoulliCluster

/-! # A small exit sum from a summable two-point function

The bond `(b,e)` leaves `S` from `b` in direction `e`. Its coefficient
is the parameter times the probability of reaching `b` inside `S` on the
ambient bits. Summability controls all sufficiently large finite sets.
Continuity on one fixed set then allows a small increase of the parameter.
-/

noncomputable section
open Filter Topology MeasureTheory
open scoped Classical
namespace PercolationIR.ExitBox
open FirstEdgeFinite BoxExhaustion KernelLimit BernoulliCluster

variable {d : ℕ}

/-- A site is counted once per outgoing direction, including at corners. -/
def exits (S : Finset (Site d)) : Finset (Site d × Site d) :=
  (S ×ˢ directions d).filter fun be => be.1 + be.2 ∉ S

theorem mem_exits {S : Finset (Site d)} {be : Site d × Site d} :
    be ∈ exits S ↔ be.1 ∈ S ∧ be.2 ∈ directions d ∧ be.1 + be.2 ∉ S := by
  simp only [exits, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Convert a nearest-neighbour step crossing the boundary to the exit index. -/
theorem mem_exits_sub {S : Finset (Site d)} {b y : Site d} :
    (b, y - b) ∈ exits S ↔ b ∈ S ∧ (lattice d).Adj b y ∧ y ∉ S := by
  rw [mem_exits, lattice_adj]
  simp only [add_sub_cancel]

/-- The interior event uses the actual induced graph with free boundary. -/
def exitWeight (S : Finset (Site d)) (p : unitInterval) (be : Site d × Site d) : ℝ :=
  (p : ℝ) * (μ d p).real (boxEvent (lattice d) S 0 be.1)

def exitSum (S : Finset (Site d)) (p : unitInterval) : ℝ :=
  ∑ be ∈ exits S, exitWeight S p be

theorem exitSum_eq (S : Finset (Site d)) (p : unitInterval) :
    exitSum S p = (p : ℝ) * ∑ be ∈ exits S, (μ d p).real (boxEvent (lattice d) S 0 be.1) := by
  rw [Finset.mul_sum]
  rfl

theorem exitWeight_nonneg (S : Finset (Site d)) (p : unitInterval) (be : Site d × Site d) :
    0 ≤ exitWeight S p be := mul_nonneg p.property.1 measureReal_nonneg

theorem exitSum_nonneg (S : Finset (Site d)) (p : unitInterval) : 0 ≤ exitSum S p :=
  Finset.sum_nonneg fun be _ => exitWeight_nonneg S p be

theorem exitWeight_le (S : Finset (Site d)) (p : unitInterval) (be : Site d × Site d) :
    exitWeight S p be ≤ realKernel d p be.1 := by
  rw [realKernel_eq, exitWeight]
  exact (mul_le_of_le_one_left measureReal_nonneg p.property.2).trans
    (measureReal_mono (boxEvent_subset (lattice d) S 0 be.1))

/-- Each fixed finite box has a continuous two-point probability, including
at parameters zero and one and for missing endpoints. -/
theorem continuous_box (S : Finset (Site d)) (x : Site d) :
    Continuous (fun p : unitInterval => (μ d p).real (boxEvent (lattice d) S 0 x)) := by
  by_cases h : 0 ∈ S ∧ x ∈ S
  · let a : (S : Set (Site d)) := ⟨0, h.1⟩
    let b : (S : Set (Site d)) := ⟨x, h.2⟩
    have he (p : unitInterval) : (μ d p).real (boxEvent (lattice d) S 0 x) =
        tau ((lattice d).induce (S : Set (Site d))) p a b :=
      (tau_induce_eq (lattice d) p S a b).symm
    simp only [he]
    exact (continuous_tau _ a b).comp continuous_subtype_val
  · have he : boxEvent (lattice d) S 0 x = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro ω ⟨h0, hx, _⟩
      exact h ⟨h0, hx⟩
    simp only [he, measureReal_empty]
    exact continuous_const

theorem continuous_exitSum (S : Finset (Site d)) : Continuous (exitSum S) := by
  unfold exitSum exitWeight
  exact continuous_finsetSum _ fun be _ => continuous_subtype_val.mul (continuous_box S be.1)

/-- A summable majorant on pairs is the full kernel at the inner endpoint
times the indicator of the finite step set. Once `S` contains the outer
endpoints of a finite set of pairs, no exit can belong to that set. -/
theorem tendsto_exitSum (q : unitInterval) (ht : Summable (realKernel d q)) :
    Tendsto (fun S : Finset (Site d) => exitSum S q) atTop (𝓝 0) := by
  let w : Site d → ℝ := fun e => if e ∈ directions d then 1 else 0
  have hw : Summable w := summable_of_ne_finset_zero (s := directions d) fun _ h => ite_eq_right h
  have hn : 0 ≤ realKernel d q := by
    rw [realKernel_eq]
    exact fun _ => measureReal_nonneg
  have hw0 : 0 ≤ w := by
    intro e
    change 0 ≤ if e ∈ directions d then (1 : ℝ) else 0
    split <;> norm_num
  have hsum := ht.mul_of_nonneg hw hn hw0
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun S =>
    ha.trans_le (exitSum_nonneg S q), ?_⟩
  intro ε hε
  obtain ⟨F, hF⟩ := hsum.vanishing (e := Set.Iio ε) (gt_mem_nhds hε)
  let head := fun be : Site d × Site d => be.1 + be.2
  filter_upwards [eventually_ge_atTop (F.image head)] with S hS
  have hdis : Disjoint (exits S) F := by
    refine Finset.disjoint_left.mpr fun be hbe hbF => ?_
    exact (mem_exits.mp hbe).2.2 (hS (Finset.mem_image_of_mem head hbF))
  refine lt_of_le_of_lt ?_ (show (∑ be ∈ exits S, realKernel d q be.1 * w be.2) < ε from
    hF (exits S) hdis)
  refine Finset.sum_le_sum fun be hbe => ?_
  rw [show w be.2 = 1 from ite_eq_left (mem_exits.mp hbe).2.1, mul_one]
  exact exitWeight_le S q be

/-- The standard lattice cube, as a finite set for summing over bonds. -/
def cube (d n : ℕ) : Finset (Site d) := ((cubes d).finite n).toFinset

theorem coe_cube (d n : ℕ) : (cube d n : Set (Site d)) = cubes d n :=
  ((cubes d).finite n).coe_toFinset

theorem zero_mem_cube (d n : ℕ) : (0 : Site d) ∈ cube d n := by
  apply ((cubes d).finite n).mem_toFinset.mpr
  intro i
  change -(n : ℤ) ≤ 0 ∧ 0 ≤ (n : ℤ)
  omega

theorem cube_limit (q : unitInterval) (ht : Summable (realKernel d q)) :
    Tendsto (fun n => exitSum (cube d n) q) atTop (𝓝 0) := by
  have hc : Tendsto (cube d) atTop atTop := by
    refine tendsto_atTop.mpr fun S => ?_
    filter_upwards [eventually_inside (cubes d) S.finite_toSet] with n hn
    exact fun _ hx => ((cubes d).finite n).mem_toFinset.mpr (hn hx)
  exact (tendsto_exitSum q ht).comp hc

theorem exists_cube (q : unitInterval) (ht : Summable (realKernel d q)) :
    ∃ n, exitSum (cube d n) q < 1 :=
  ((cube_limit q ht).eventually_lt_const zero_lt_one).exists

/-- Keep the same finite box throughout a closed right interval. The upper
cap can be chosen in advance, for example within the range of a BK lemma. -/
theorem right_interval {S : Finset (Site d)} {q cap : unitInterval}
    (hcap : q < cap) (h : exitSum S q < 1) :
    ∃ p : unitInterval, q < p ∧ p < cap ∧ ∀ t ∈ Set.Icc q p, exitSum S t < 1 := by
  have hu : {t | exitSum S t < 1} ∈ 𝓝[>] q :=
    mem_nhdsWithin_of_mem_nhds (((continuous_exitSum S).tendsto q).eventually_lt_const h)
  obtain ⟨b, hb, hsub⟩ := (nhdsGT_basis_of_exists_gt ⟨cap, hcap⟩).mem_iff.mp hu
  obtain ⟨p, hp, hpb⟩ := exists_between (lt_min hb hcap)
  obtain ⟨hpb', hpc⟩ := lt_min_iff.mp hpb
  refine ⟨p, hp, hpc, fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with rfl | hqt
  · exact h
  · exact hsub ⟨hqt, ht.2.trans_lt hpb'⟩

/-- Exit criterion available for a strictly larger parameter in a fixed cube. -/
theorem exists_cube_interval {q cap : unitInterval} (hcap : q < cap)
    (ht : Summable (realKernel d q)) :
    ∃ n, ∃ p : unitInterval, q < p ∧ p < cap ∧
      ∀ t ∈ Set.Icc q p, exitSum (cube d n) t < 1 := by
  obtain ⟨n, hn⟩ := exists_cube q ht
  exact ⟨n, right_interval hcap hn⟩

/-- Finite-set interface for the first-exit argument. -/
theorem exists_larger {q cap : unitInterval} (hcap : q < cap)
    (ht : Summable (realKernel d q)) :
    ∃ (S : Finset (Site d)) (p : unitInterval), 0 ∈ S ∧ q < p ∧ p < cap ∧ exitSum S p < 1 := by
  obtain ⟨n, p, hqp, hpc, h⟩ := exists_cube_interval hcap ht
  exact ⟨cube d n, p, zero_mem_cube d n, hqp, hpc, h p ⟨hqp.le, le_rfl⟩⟩

end PercolationIR.ExitBox
