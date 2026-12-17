import PercolationIR.TiltMass
import PercolationIR.FiniteRusso

/-! # Counting the edges revealed by a finite root cluster

An internal edge occurs in two incidence sets but only once in their union.
Deleting one edge preserves whether the root reaches at least one of its
endpoints. Hence its own bit is independent of its inclusion in `revealed`.
-/

noncomputable section
open scoped Classical
open SimpleGraph
namespace PercolationIR.TiltCount
open FirstEdgeFinite PivotalBridge ClusterResampling TiltMass FiniteRusso

variable {V : Type*} [Fintype V]

/-- Only actual edges of `G` occur in the union of the incident edge sets. -/
theorem revealed_eq_biUnion (G : SimpleGraph V) (r : V) (ω : Config (Sym2 V)) :
    revealed G r ω = (cluster G r ω).biUnion (fun x => G.incidenceFinset x) := by
  ext e
  rw [mem_revealed, Finset.mem_biUnion]
  constructor
  · rintro ⟨he, x, hxe, hx⟩
    exact ⟨x, hx, mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp he, hxe⟩⟩
  · rintro ⟨x, hx, he⟩
    obtain ⟨he, hxe⟩ := mem_incidenceFinset.mp he
    exact ⟨mem_edgeFinset.mpr he, x, hxe, hx⟩

theorem card_revealed_le (G : SimpleGraph V) (r : V) {D : ℕ}
    (hD : ∀ x, (G.neighborFinset x).card ≤ D) (ω : Config (Sym2 V)) :
    (revealed G r ω).card ≤ D * (cluster G r ω).card := by
  rw [revealed_eq_biUnion, Nat.mul_comm]
  refine Finset.card_biUnion_le_card_mul _ _ _ fun x _ => ?_
  rw [G.card_incidenceFinset_eq_degree]
  exact hD x

/-- If neither endpoint is reachable after deletion, restoring the bit
changes no edge incident to the smaller cluster, so that cluster is unchanged. -/
theorem touching_delete_iff (G : SimpleGraph V) (r : V) (e : Sym2 V) (ω : Config (Sym2 V)) :
    e ∈ touching (cluster (G.deleteEdges {e}) r ω) ↔ e ∈ touching (cluster G r ω) := by
  constructor
  · rintro ⟨x, hx, h⟩
    rw [mem_cluster, conn, openGraph_delete] at h
    exact ⟨x, hx, mem_cluster.mpr (h.mono (deleteEdges_le _))⟩
  · intro ht
    by_contra hn
    have hdel : cluster (G.deleteEdges {e}) r ω = cluster G r (Function.update ω e false) := by
      ext x
      rw [mem_cluster, mem_cluster, conn, conn, force_false_eq_delete]
    rw [hdel] at hn
    have hsame : cluster G r ω = cluster G r (Function.update ω e false) := by
      apply cluster_eq_of_agree
      intro f hf
      have hne : f ≠ e := fun h => hn (h ▸ hf)
      exact (Function.update_of_ne hne false ω).symm
    exact hn (hsame ▸ ht)

variable [DecidableEq V]

/-- Sum the contact probabilities over the graph edges, counting each edge once. -/
theorem expect_card_revealed_eq_sum_prob (G : SimpleGraph V) (p : ℝ) (r : V) :
    expect p (fun ω => ((revealed G r ω).card : ℝ)) =
      ∑ e ∈ G.edgeFinset, prob p (fun ω => e ∈ touching (cluster G r ω)) := by
  unfold revealed
  simp_rw [← Finset.sum_boole]
  rw [expect_sum p G.edgeFinset (fun e ω => if e ∈ touching (cluster G r ω) then 1 else 0)]
  exact Finset.sum_congr rfl fun e _ => expect_indicator p _

/-- Expected number of revealed edges, with susceptibility in two-point form. -/
theorem expect_card_revealed_le (G : SimpleGraph V) (r : V) {D : ℕ}
    (hD : ∀ x, (G.neighborFinset x).card ≤ D) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    expect p (fun ω => ((revealed G r ω).card : ℝ)) ≤ (D : ℝ) * ∑ t, tau G p r t := by
  rw [← expect_clusterVolume, expect, expect, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [mul_left_comm (D : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hp hp' ω)
  change _ ≤ (D : ℝ) * ((cluster G r ω).card : ℝ)
  rw [← Nat.cast_mul, Nat.cast_le]
  exact card_revealed_le G r hD ω

theorem touching_flip_iff (G : SimpleGraph V) (r : V) (e : Sym2 V) (ω : Config (Sym2 V)) :
    e ∈ touching (cluster G r (flip e ω)) ↔ e ∈ touching (cluster G r ω) := by
  rw [← touching_delete_iff G r e (flip e ω), ← touching_delete_iff G r e ω]
  have hdel : cluster (G.deleteEdges {e}) r (flip e ω) = cluster (G.deleteEdges {e}) r ω := by
    ext x
    rw [mem_cluster, mem_cluster, conn, conn, openGraph_flip_delete G {e} (Set.mem_singleton e)]
  rw [hdel]

theorem mem_revealed_flip (G : SimpleGraph V) (r : V) (e : Sym2 V) (ω : Config (Sym2 V)) :
    e ∈ revealed G r (flip e ω) ↔ e ∈ revealed G r ω := by
  rw [mem_revealed, mem_revealed, touching_flip_iff]

/-- Independence for every unordered pair, including unused coordinates. -/
theorem prob_open_and_touching (G : SimpleGraph V) (p : ℝ) (r : V) (e : Sym2 V) :
    prob p (fun ω => ω e = true ∧ e ∈ touching (cluster G r ω)) =
      p * prob p (fun ω => e ∈ touching (cluster G r ω)) :=
  prob_open_and p e _ (touching_flip_iff G r e)

/-- The same identity with the actual graph-edge restriction included. -/
theorem prob_open_and_revealed (G : SimpleGraph V) (p : ℝ) (r : V) (e : Sym2 V) :
    prob p (fun ω => ω e = true ∧ e ∈ revealed G r ω) =
      p * prob p (fun ω => e ∈ revealed G r ω) :=
  prob_open_and p e _ (mem_revealed_flip G r e)

private theorem prob_bit_and_of_open {E : Type*} [Fintype E] [DecidableEq E]
    (p : ℝ) (e : E) (A : Config E → Prop)
    (hop : prob p (fun ω => ω e = true ∧ A ω) = p * prob p A) (b : Bool) :
    prob p (fun ω => ω e = b ∧ A ω) = factor p b * prob p A := by
  cases b with
  | true => exact hop
  | false =>
    change _ = (1 - p) * prob p A
    rw [sub_mul, one_mul, ← hop]
    unfold prob
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases h : ω e <;> simp [h]

theorem prob_bit_and_touching (G : SimpleGraph V) (p : ℝ) (r : V) (e : Sym2 V) (b : Bool) :
    prob p (fun ω => ω e = b ∧ e ∈ touching (cluster G r ω)) =
      factor p b * prob p (fun ω => e ∈ touching (cluster G r ω)) :=
  prob_bit_and_of_open p e _ (prob_open_and_touching G p r e) b

theorem prob_bit_and_revealed (G : SimpleGraph V) (p : ℝ) (r : V) (e : Sym2 V) (b : Bool) :
    prob p (fun ω => ω e = b ∧ e ∈ revealed G r ω) =
      factor p b * prob p (fun ω => e ∈ revealed G r ω) :=
  prob_bit_and_of_open p e _ (prob_open_and_revealed G p r e) b

end PercolationIR.TiltCount
