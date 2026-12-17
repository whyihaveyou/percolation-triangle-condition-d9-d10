import PercolationIR.PathBK
import PercolationIR.DisjointPaths

/-! # Root-star comparison for a connection from a seed

Cut a simple path at `v`. If it visits `v`, the continuation cannot return
to `u`. Its open witness thus works in the graph with the entire star of `u`
deleted. Vertices remain in the graph, so a zero-length path is still allowed.
-/

open scoped Classical
open SimpleGraph MeasureTheory
namespace PercolationIR.SeedDetour
open FirstEdgeFinite BoxExhaustion DisjointPaths FiniteBK ActiveLaw PathBK

variable {V : Type*} {G : SimpleGraph V} {u v x : V} {ω : Config (Sym2 V)}

/-- A nonempty prefix of a simple path leaves its start out of the suffix. -/
theorem suffix_avoids_start {a : G.Walk u v} {b : G.Walk v x}
    (huv : u ≠ v) (hp : (a.append b).IsPath) : u ∉ b.support := by
  cases a with
  | nil => exact (huv rfl).elim
  | cons h q =>
    have hn := hp.support_nodup
    rw [Walk.cons_append, Walk.support_cons, List.nodup_cons] at hn
    exact fun hu => hn.1 (q.support_subset_support_append_right b hu)

/-- Transfer the very same edge witness to a graph with one star deleted. -/
theorem witness_delete_star [DecidableEq V] (w : (openGraph G ω).Walk u x)
    (hv : v ∉ w.support) :
    Witness (G.deleteEdges {e | v ∈ e}) u x ω w.edges.toFinset := by
  let H := G.deleteEdges {e | v ∈ e}
  have he : ∀ e ∈ w.edges, e ∈ (openGraph H ω).edgeSet := by
    intro e he
    rw [openGraph_delete, edgeSet_deleteEdges]
    exact ⟨w.edges_subset_edgeSet he, fun hv' => hv (Walk.mem_support_of_mem_edges he hv')⟩
  have hw := walk_witness (w.transfer (openGraph H ω) he)
  rw [Walk.edges_transfer] at hw
  exact hw

/-- The two witnesses on a path through `v` are disjoint as unordered edge
sets, with the second witness already valid after the root-star deletion. -/
theorem detour_witnesses (huv : u ≠ v) {w : (openGraph G ω).Walk u x}
    (hw : w.IsPath) (hv : v ∈ w.support) :
    ∃ A B : Finset (Sym2 V), Witness G u v ω A ∧
      Witness (G.deleteEdges {e | u ∈ e}) v x ω B ∧ Disjoint A B := by
  obtain ⟨a, b, _, _, hab, rfl⟩ := split_path hw hv
  exact ⟨_, _, walk_witness a, witness_delete_star b (suffix_avoids_start huv hw),
    List.disjoint_toFinset_iff_disjoint.mpr hab⟩

/-- A pointwise cover before applying the probability law. -/
theorem detour_cover (G : SimpleGraph V) (huv : u ≠ v) (x : V) :
    event G u x ⊆ event (G.deleteEdges {e | v ∈ e}) u x ∪
      certified (DisjointOccur (link G u v) (link (G.deleteEdges {e | u ∈ e}) v x)) := by
  intro ω h
  obtain ⟨w, hw⟩ := Reachable.exists_isPath (show conn G u x ω from h)
  by_cases hv : v ∈ w.support
  · obtain ⟨A, B, ha, hb, hab⟩ := detour_witnesses huv hw hv
    refine Or.inr ⟨A ∪ B, ?_, A, B, Finset.coe_subset.mpr Finset.subset_union_left,
      Finset.coe_subset.mpr Finset.subset_union_right, Finset.disjoint_coe.mpr hab,
      link_of_witness ha, link_of_witness hb⟩
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact (ha.1 e he).2
    · exact (hb.1 e he).2
  · have ha := witness_delete_star w hv
    exact Or.inl (ha.2 ω fun e he => (ha.1 e he).2)

/-- Root-star comparison, including `x = u` and the empty suffix `x = v`. -/
theorem fullTau_detour [Countable V] (G : SimpleGraph V) (p : unitInterval)
    (hp : (p : ℝ) ≤ 1/2) (huv : u ≠ v) (x : V) :
    fullTau G p u x ≤ fullTau (G.deleteEdges {e | v ∈ e}) p u x +
      fullTau G p u v * fullTau (G.deleteEdges {e | u ∈ e}) p v x := by
  have h := bk p hp (increasing_link G u v) (increasing_link (G.deleteEdges {e | u ∈ e}) v x)
  rw [certified_link, certified_link] at h
  unfold fullTau
  exact (measureReal_mono (detour_cover G huv x)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl h))

/-- Off-diagonal form with the target inferred from the inequality `x ≠ u`. -/
theorem fullTau_detour_offDiag [Countable V] (G : SimpleGraph V) (p : unitInterval)
    (hp : (p : ℝ) ≤ 1/2) (huv : u ≠ v) (_hxu : x ≠ u) :
    fullTau G p u x ≤ fullTau (G.deleteEdges {e | v ∈ e}) p u x +
      fullTau G p u v * fullTau (G.deleteEdges {e | u ∈ e}) p v x :=
  fullTau_detour G p hp huv x

/-- The diagonal is already accounted for by the first term alone. -/
theorem fullTau_detour_diag (G : SimpleGraph V) (p : unitInterval) (u v : V) :
    fullTau G p u u = fullTau (G.deleteEdges {e | v ∈ e}) p u u := by
  rw [fullTau_self, fullTau_self]

end PercolationIR.SeedDetour
