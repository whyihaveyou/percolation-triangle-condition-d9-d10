import PercolationIR.BoxExhaustion

/-! # The direct bond and its bypass

For adjacent vertices the connection event is the union of the direct bond
and a connection in the graph with this bond deleted. Compute their overlap
from the finite Bernoulli law and pass to a common free-box exhaustion.
-/

open scoped Classical
open Filter Topology SimpleGraph MeasureTheory ProbabilityTheory
namespace PercolationIR.SeedBypass
open FirstEdgeFinite BoxExhaustion

variable {V : Type*} {a b : V}

/-- Pathwise decomposition on the same configuration of unordered pairs. -/
theorem event_adj_eq_union (G : SimpleGraph V) (hab : G.Adj a b) :
    event G a b = {ω | ω s(a,b) = true} ∪ event (G.deleteEdges {s(a,b)}) a b := by
  ext ω
  constructor
  · intro h
    by_cases he : ω s(a,b) = true
    · exact Or.inl he
    · right
      have hsub : openGraph G ω ≤ openGraph (G.deleteEdges {s(a,b)}) ω := by
        intro x y hxy
        refine ⟨deleteEdges_adj.mpr ⟨hxy.1, ?_⟩, hxy.2⟩
        intro hmem
        have heq : s(x,y) = s(a,b) := Set.mem_singleton_iff.mp hmem
        exact he ((congrArg ω heq).symm.trans hxy.2)
      exact Reachable.mono hsub h
  · rintro (he | h)
    · exact (show (openGraph G ω).Adj a b from ⟨hab, he⟩).reachable
    · change (openGraph (G.deleteEdges {s(a,b)}) ω).Reachable a b at h
      rw [openGraph_delete] at h
      exact h.mono (deleteEdges_le _)

/-- On a finite graph the overlap has probability `p` times the bypass
probability by the finite bit-flip factorization. -/
theorem tau_adj_bypass [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : unitInterval) (hab : G.Adj a b) :
    tau G p a b = (p : ℝ) + (1 - (p : ℝ)) * tau (G.deleteEdges {s(a,b)}) p a b := by
  let A : Set (Config (Sym2 V)) := {ω | ω s(a,b) = true}
  let H := G.deleteEdges {s(a,b)}
  let ν := law (Sym2 V) p
  have hA : ν.real A = (p : ℝ) := by
    have hm := measurePreserving_eval_infinitePi
      (fun _ : Sym2 V => bernoulliMeasure true false p) s(a,b)
    exact (hm.measureReal_preimage (measurableSet_singleton true).nullMeasurableSet).trans
      (bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
        (Set.mem_singleton true) (by simp))
  have hAB : ν.real (A ∩ event H a b) = (p : ℝ) * tau H p a b := by
    exact (law_finite p (fun ω => ω s(a,b) = true ∧ conn H a b ω)).trans
      (prob_open_conn_delete G p {s(a,b)} (Set.mem_singleton _) a b)
  have hu : ν.real (A ∪ event H a b) = tau G p a b := by
    change ν.real ({ω | ω s(a,b) = true} ∪ event (G.deleteEdges {s(a,b)}) a b) = _
    rw [← event_adj_eq_union G hab]
    exact fullTau_finite G p a b
  have hB : ν.real (event H a b) = tau H p a b := fullTau_finite H p a b
  have h := measureReal_union_add_inter (μ := ν) (s := A) (measurable_event H a b)
  rw [hu, hAB, hA, hB] at h
  change tau G p a b = (p : ℝ) + (1 - (p : ℝ)) * tau H p a b
  rw [sub_mul, one_mul, ← add_sub_assoc]
  exact eq_sub_of_add_eq h

/-- Deletion commutes with restriction when both endpoints belong to the box. -/
theorem induce_delete_pair (G : SimpleGraph V) (S : Set V) (u v : S) :
    (G.deleteEdges {s(u.val,v.val)}).induce S = (G.induce S).deleteEdges {s(u,v)} := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  simp only [induce_adj, deleteEdges_adj, Set.mem_singleton_iff]
  have hinj := Sym2.map.injective (Subtype.val_injective (p := (· ∈ S)))
  rw [← Sym2.map_mk Subtype.val x y, ← Sym2.map_mk Subtype.val u v, hinj.eq_iff]

/-- The exact adjacent two-point identity for the full Bernoulli product
law on an arbitrary countable graph, including `p = 0` and `p = 1`. -/
theorem fullTau_adj_bypass [Countable V] (G : SimpleGraph V) (p : unitInterval)
    (hab : G.Adj a b) :
    fullTau G p a b = (p : ℝ) + (1 - (p : ℝ)) * fullTau (G.deleteEdges {s(a,b)}) p a b := by
  let K : Set.FiniteExhaustion (Set.univ : Set V) := Set.countable_univ.finiteExhaustion
  have ht := (box_convergence G p K a b).2
  have hd := (box_convergence (G.deleteEdges {s(a,b)}) p K a b).2
  refine tendsto_nhds_unique_of_eventuallyEq ht
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hd)) ?_
  filter_upwards [eventually_inside K ((Set.finite_singleton b).insert a)] with n hn
  let u : K n := ⟨a, hn (Set.mem_insert _ _)⟩
  let v : K n := ⟨b, hn (Set.mem_insert_of_mem _ (Set.mem_singleton b))⟩
  let : Fintype (K n) := Fintype.ofFinite _
  have h := tau_adj_bypass (G.induce (K n)) p (a := u) (b := v) (induce_adj.mpr hab)
  rw [← induce_delete_pair G (K n) u v, tau_induce_eq, tau_induce_eq] at h
  exact h

end PercolationIR.SeedBypass
