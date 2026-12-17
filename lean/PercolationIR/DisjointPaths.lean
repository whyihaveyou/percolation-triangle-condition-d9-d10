import PercolationIR.FirstEdgeFinite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! # Disjoint paths for the two-arm and three-arm decompositions

All walks use unordered edges in `Sym2 V`. The ambient simple graph may be
infinite. Vertices may coincide and a path may have length zero. The third
arm ends at the first visit to the support of a fixed simple path.
-/

open SimpleGraph
namespace PercolationIR.DisjointPaths
open FirstEdgeFinite

variable {V : Type*} {H G : SimpleGraph V} {x y w z u v : V}

/-- Cut a simple path at a specified vertex. The pieces reconstruct the
original walk and have disjoint edge lists, even at the endpoints. -/
theorem split_path {p : H.Walk x z} (hp : p.IsPath) (hy : y ∈ p.support) :
    ∃ (a : H.Walk x y) (b : H.Walk y z), a.IsPath ∧ b.IsPath ∧
      a.edges.Disjoint b.edges ∧ a.append b = p := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hp.mem_support_iff_exists_append.mp hy
  exact ⟨a, b, ha, hb, ((Walk.isTrail_append a b).mp hp.isTrail).2.2, rfl⟩

/-- If every common vertex equals `z`, a common edge would be a loop. -/
theorem edges_disjoint_of_meet_only {p : H.Walk x y} {q : H.Walk u v}
    (h : ∀ t ∈ p.support, t ∈ q.support → t = z) : p.edges.Disjoint q.edges := by
  rintro ⟨a, b⟩ hp hq
  have ha := h a (p.fst_mem_support_of_mem_edges hp) (q.fst_mem_support_of_mem_edges hq)
  have hb := h b (p.snd_mem_support_of_mem_edges hp) (q.snd_mem_support_of_mem_edges hq)
  exact (p.adj_of_mem_edges hp).ne (ha.trans hb.symm)

/-- Stop a simple path `q` at its first visit to `p`. Its initial segment
uses only edges of `q` and meets `p` only at its terminal vertex. -/
theorem first_hit (p : H.Walk x y) {q : H.Walk w u} (hq : q.IsPath)
    (meet : ∃ t, t ∈ p.support ∧ t ∈ q.support) :
    ∃ z ∈ p.support, ∃ c : H.Walk w z, c.IsPath ∧ c.edges ⊆ q.edges ∧
      (∀ t ∈ p.support, t ∈ c.support → t = z) ∧ p.edges.Disjoint c.edges := by
  classical
  obtain ⟨t, htp, htq⟩ := meet
  have h : {i ∈ p.support.toFinset | i ∈ q.support}.Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr htp, htq⟩⟩
  obtain ⟨z, hzp, hzq, hfirst⟩ :=
    q.exists_mem_support_forall_mem_support_imp_eq p.support.toFinset h
  have honly : ∀ t ∈ p.support, t ∈ (q.takeUntil z hzq).support → t = z :=
    fun _ ht => hfirst _ (List.mem_toFinset.mpr ht)
  exact ⟨z, List.mem_toFinset.mp hzp, q.takeUntil z hzq, hq.takeUntil hzq,
    q.edges_takeUntil_subset_edges hzq, honly, edges_disjoint_of_meet_only honly⟩

/-- Branch on a prescribed simple `x` to `y` path. The first two arms
reconstruct it after reversing the second one. All arms point towards `z`. -/
theorem branch_on_path {p : H.Walk x y} (hp : p.IsPath) (hw : H.Reachable w x) :
    ∃ z ∈ p.support, ∃ (a : H.Walk x z) (b : H.Walk y z) (c : H.Walk w z),
      a.IsPath ∧ b.IsPath ∧ c.IsPath ∧ a.edges.Disjoint b.edges ∧
      a.edges.Disjoint c.edges ∧ b.edges.Disjoint c.edges ∧ a.append b.reverse = p := by
  obtain ⟨q, hq⟩ := hw.exists_isPath
  obtain ⟨z, hz, c, hc, _, _, hpc⟩ :=
    first_hit p hq ⟨x, p.start_mem_support, q.end_mem_support⟩
  obtain ⟨a, b, ha, hb, hab, habp⟩ := split_path hp hz
  rw [← habp, Walk.edges_append] at hpc
  refine ⟨z, hz, a, b.reverse, c, ha, hb.reverse, hc, ?_, ?_, ?_, ?_⟩
  · intro e hea heb
    exact hab hea (by simpa only [Walk.edges_reverse, List.mem_reverse] using heb)
  · exact fun _ hea hec => hpc (List.mem_append.mpr (.inl hea)) hec
  · intro e heb hec
    rw [Walk.edges_reverse, List.mem_reverse] at heb
    exact hpc (List.mem_append.mpr (.inr heb)) hec
  · rw [Walk.reverse_reverse, habp]

/-- Three vertices in a common component have three pairwise edge-disjoint
simple paths to one branch vertex. No distinctness assumptions are needed. -/
theorem branch_point (hxy : H.Reachable x y) (hxw : H.Reachable x w) :
    ∃ (z : V) (a : H.Walk x z) (b : H.Walk y z) (c : H.Walk w z),
      a.IsPath ∧ b.IsPath ∧ c.IsPath ∧ a.edges.Disjoint b.edges ∧
        a.edges.Disjoint c.edges ∧ b.edges.Disjoint c.edges := by
  obtain ⟨p, hp⟩ := hxy.exists_isPath
  obtain ⟨z, _, a, b, c, ha, hb, hc, hab, hac, hbc, _⟩ := branch_on_path hp hxw.symm
  exact ⟨z, a, b, c, ha, hb, hc, hab, hac, hbc⟩

variable {ω : Config (Sym2 V)}

/-- The three arms live in the same open configuration. -/
theorem conn_branch_point (hxy : conn G x y ω) (hxw : conn G x w ω) :
    ∃ (z : V) (a : (openGraph G ω).Walk x z) (b : (openGraph G ω).Walk y z)
        (c : (openGraph G ω).Walk w z),
      a.IsPath ∧ b.IsPath ∧ c.IsPath ∧ a.edges.Disjoint b.edges ∧
        a.edges.Disjoint c.edges ∧ b.edges.Disjoint c.edges :=
  branch_point hxy hxw

/-- A finite set of open bonds sufficient to force connection. The bits
outside `F` may be changed arbitrarily, including all being closed. -/
def Witness (G : SimpleGraph V) (x y : V) (ω : Config (Sym2 V)) (F : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ F, e ∈ G.edgeSet ∧ ω e = true) ∧
    ∀ η : Config (Sym2 V), (∀ e ∈ F, η e = true) → conn G x y η

/-- The unordered edges of any open walk form a finite positive witness. -/
theorem walk_witness [DecidableEq V] (p : (openGraph G ω).Walk x y) :
    Witness G x y ω p.edges.toFinset := by
  constructor
  · rintro ⟨i, j⟩ he
    exact p.adj_of_mem_edges (List.mem_toFinset.mp he)
  · intro η hη
    refine ⟨p.transfer (openGraph G η) ?_⟩
    rintro ⟨i, j⟩ he
    exact ⟨(p.adj_of_mem_edges he).1, hη _ (List.mem_toFinset.mpr he)⟩

/-- Two disjoint witnesses for passage through a specified vertex on a
simple path. The statement includes the empty witness at either endpoint. -/
theorem split_witnesses {p : (openGraph G ω).Walk x z} (hp : p.IsPath) (hy : y ∈ p.support) :
    ∃ A B : Finset (Sym2 V), Witness G x y ω A ∧ Witness G y z ω B ∧ Disjoint A B := by
  classical
  obtain ⟨a, b, _, _, hab, _⟩ := split_path hp hy
  exact ⟨_, _, walk_witness a, walk_witness b, List.disjoint_toFinset_iff_disjoint.mpr hab⟩

/-- The tree decomposition with explicit finite witnesses on one sample. -/
theorem branch_witnesses (hxy : conn G x y ω) (hxw : conn G x w ω) :
    ∃ (z : V) (A B C : Finset (Sym2 V)),
      Witness G x z ω A ∧ Witness G y z ω B ∧ Witness G w z ω C ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C := by
  classical
  obtain ⟨z, a, b, c, _, _, _, hab, hac, hbc⟩ := conn_branch_point hxy hxw
  exact ⟨z, _, _, _, walk_witness a, walk_witness b, walk_witness c,
    List.disjoint_toFinset_iff_disjoint.mpr hab, List.disjoint_toFinset_iff_disjoint.mpr hac,
    List.disjoint_toFinset_iff_disjoint.mpr hbc⟩

/-- Pathwise cover for a deleted cluster. If every `u` to `v` walk in the
second sample hits the `x` cluster of the first, split a simple walk at a hit
`y` and branch the first sample at `z`. Disjointness is within each sample. -/
theorem deletion_witnesses {η : Config (Sym2 V)} (hxw : conn G x w ω) (huv : conn G u v η)
    (blocked : ¬ ∃ p : (openGraph G η).Walk u v, ∀ t ∈ p.support, ¬ conn G x t ω) :
    ∃ (y z : V) (A B C D E : Finset (Sym2 V)),
      Witness G x z ω A ∧ Witness G w z ω B ∧ Witness G y z ω C ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      Witness G u y η D ∧ Witness G y v η E ∧ Disjoint D E := by
  classical
  obtain ⟨p, hp⟩ := Reachable.exists_isPath huv
  have hit : ∃ y ∈ p.support, conn G x y ω := by
    by_contra hn
    exact blocked ⟨p, fun t ht h => hn ⟨t, ht, h⟩⟩
  obtain ⟨y, hy, hxy⟩ := hit
  obtain ⟨D, E, hD, hE, hDE⟩ := split_witnesses hp hy
  obtain ⟨z, A, B, C, hA, hB, hC, hAB, hAC, hBC⟩ := branch_witnesses hxw hxy
  exact ⟨y, z, A, B, C, D, E, hA, hB, hC, hAB, hAC, hBC, hD, hE, hDE⟩

end PercolationIR.DisjointPaths
