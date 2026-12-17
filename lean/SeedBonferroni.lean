import PercolationIR.StarGraph

/-! # Second-order lower bound at the root star

Group configurations by `FirstEdgeFinite.starSet G x t`. A group with `k`
surviving neighbours contributes `k` single witnesses and `k * (k - 1)`
ordered pairs of distinct witnesses. Both connections in a pair are tested
in the same configuration of the graph with all edges incident to `x` deleted.
-/

noncomputable section
open scoped Classical
open SimpleGraph

namespace PercolationIR.SeedBonferroni
open FirstEdgeFinite

/-- Bonferroni for `k` independent star bits. The increment for the next bit
is `p * (1 - p)^k`, bounded below by `p * (1 - k * p)`. -/
theorem star_bonferroni {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) :
    p * (k : ℝ) - p ^ 2 / 2 * ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 - (1 - p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := one_add_mul_le_pow (a := -p) (by linarith only [hp']) k
    rw [← sub_eq_add_neg] at h
    rw [Nat.cast_succ, pow_succ (1 - p) k]
    linarith only [ih, mul_le_mul_of_nonneg_left h hp]

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- On each fibre, sum the masses of exactly the indices selected by `U S`. -/
private theorem sum_prob_starSet {ι : Type*} (G : SimpleGraph V) (p : ℝ) (x t : V)
    (I : Finset ι) (U : Finset V → Finset ι) (A : ι → Config (Sym2 V) → Prop)
    (hU : ∀ S ⊆ G.neighborFinset x, U S ⊆ I)
    (hA : ∀ i ∈ I, ∀ ω, A i ω ↔ i ∈ U (starSet G x t ω)) :
    (∑ i ∈ I, prob p (A i)) = ∑ S ∈ (G.neighborFinset x).powerset,
      ((U S).card : ℝ) * prob p (fun ω => starSet G x t ω = S) := by
  calc
    _ = ∑ i ∈ I, ∑ S ∈ (G.neighborFinset x).powerset,
        prob p (fun ω => starSet G x t ω = S ∧ A i ω) :=
      Finset.sum_congr rfl fun i _ => prob_partition_starSet G p x t (A i)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hsub := hU S (Finset.mem_powerset.mp hS)
      calc
        _ = ∑ i ∈ I, if i ∈ U S then prob p (fun ω => starSet G x t ω = S) else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have he : (fun ω => starSet G x t ω = S ∧ A i ω) =
              (fun ω => starSet G x t ω = S ∧ i ∈ U S) := by
            funext ω
            exact propext (and_congr_right fun h => (hA i hi ω).trans (by rw [h]))
          rw [he]
          by_cases h : i ∈ U S
          · simp only [h, and_true, ite_true]
          · simp [h, prob]
        _ = _ := by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul]

/-- The first moment of the number of neighbours connected to `t` off the star. -/
theorem sum_tau_delete_star (G : SimpleGraph V) (p : ℝ) (x t : V) :
    (∑ y ∈ G.neighborFinset x, tau (G.deleteEdges (G.incidenceSet x)) p y t) =
      ∑ S ∈ (G.neighborFinset x).powerset,
        (S.card : ℝ) * prob p (fun ω => starSet G x t ω = S) := by
  refine sum_prob_starSet G p x t (G.neighborFinset x) id
    (fun y => conn (G.deleteEdges (G.incidenceSet x)) y t) (fun _ h => h) ?_
  intro y hy ω
  simp only [id_eq, starSet, Finset.mem_filter, hy, true_and]

/-- The second factorial moment counts both orders of each distinct pair. -/
theorem sum_pair_delete_star (G : SimpleGraph V) (p : ℝ) (x t : V) :
    (∑ yz ∈ (G.neighborFinset x).offDiag, prob p (fun ω =>
      conn (G.deleteEdges (G.incidenceSet x)) yz.1 t ω ∧
      conn (G.deleteEdges (G.incidenceSet x)) yz.2 t ω)) =
      ∑ S ∈ (G.neighborFinset x).powerset,
        ((S.card : ℝ) * ((S.card : ℝ) - 1)) * prob p (fun ω => starSet G x t ω = S) := by
  refine (sum_prob_starSet G p x t (G.neighborFinset x).offDiag Finset.offDiag
    (fun yz ω => conn (G.deleteEdges (G.incidenceSet x)) yz.1 t ω ∧
      conn (G.deleteEdges (G.incidenceSet x)) yz.2 t ω)
    (fun _ h => Finset.offDiag_mono h) ?_).trans ?_
  · intro yz hyz ω
    obtain ⟨hy, hz, hne⟩ := Finset.mem_offDiag.mp hyz
    rw [Finset.mem_offDiag]
    constructor
    · exact fun h => ⟨Finset.mem_filter.mpr ⟨hy, h.1⟩, Finset.mem_filter.mpr ⟨hz, h.2⟩, hne⟩
    · exact fun h => ⟨(Finset.mem_filter.mp h.1).2, (Finset.mem_filter.mp h.2.1).2⟩
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring

/-- Second-order Bonferroni bound with ordered pairs. On the diagonal the
empty path has probability one, which still dominates the star mixture. -/
theorem first_edge_star_bonferroni (G : SimpleGraph V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (x t : V) :
    p * (∑ y ∈ G.neighborFinset x, tau (G.deleteEdges (G.incidenceSet x)) p y t) -
      p ^ 2 / 2 * (∑ yz ∈ (G.neighborFinset x).offDiag, prob p (fun ω =>
        conn (G.deleteEdges (G.incidenceSet x)) yz.1 t ω ∧
        conn (G.deleteEdges (G.incidenceSet x)) yz.2 t ω)) ≤ tau G p x t := by
  rw [sum_tau_delete_star, sum_pair_delete_star, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ S ∈ (G.neighborFinset x).powerset,
        (1 - (1 - p) ^ S.card) * prob p (fun ω => starSet G x t ω = S) := by
      refine Finset.sum_le_sum fun S _ => ?_
      rw [← mul_assoc, ← mul_assoc (p ^ 2 / 2), ← sub_mul]
      exact mul_le_mul_of_nonneg_right (star_bonferroni hp hp' S.card) (prob_nonneg hp hp' _)
    _ ≤ tau G p x t := by
      by_cases h : x = t
      · subst t
        rw [tau_self]
        have hmass := prob_partition_starSet G p x x (fun _ => True)
        simp only [prob_univ, and_true] at hmass
        refine le_trans ?_ hmass.ge
        refine Finset.sum_le_sum fun S _ => ?_
        exact mul_le_of_le_one_left (prob_nonneg hp hp' _)
          (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hp') _))
      · exact (tau_eq_sum_starSet G p h).ge

private theorem sum_offDiag_eq_sum_erase {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α × α → ℝ) :
    (∑ yz ∈ s.offDiag, f yz) = ∑ y ∈ s, ∑ z ∈ s.erase y, f (y, z) := by
  have he : s.offDiag = (s ×ˢ s).filter (fun yz => yz.1 ≠ yz.2) := by
    ext yz
    simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product, and_assoc]
  rw [he, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.filter_ne s y, Finset.sum_filter]

/-- Equivalent iterated sum with precisely the term `z = y` removed. -/
theorem first_edge_star_bonferroni_erase (G : SimpleGraph V) {p : ℝ} (hp : 0 ≤ p)
    (hp' : p ≤ 1) (x t : V) :
    p * (∑ y ∈ G.neighborFinset x, tau (G.deleteEdges (G.incidenceSet x)) p y t) -
      p ^ 2 / 2 * (∑ y ∈ G.neighborFinset x, ∑ z ∈ (G.neighborFinset x).erase y,
        prob p (fun ω => conn (G.deleteEdges (G.incidenceSet x)) y t ω ∧
          conn (G.deleteEdges (G.incidenceSet x)) z t ω)) ≤ tau G p x t := by
  simpa only [sum_offDiag_eq_sum_erase] using first_edge_star_bonferroni G hp hp' x t

end PercolationIR.SeedBonferroni
