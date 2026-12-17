import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First-edge decomposition for finite Bernoulli bond percolation

The sample space has one bit per unordered pair. The underlying simple graph
selects the usable pairs, so loops and missing bonds have unused bits. All
probabilities are sums of the explicit Bernoulli product mass.

`conn_first_edge` and `conn_first_star` are equalities of events. Different
first neighbours may witness the same connection. `prob_cover` accounts for
that overlap, while `prob_open_conn_delete` supplies the factor `p` for each
fixed choice. `first_edge_offDiag` and `first_edge_weighted` keep the exact
correction from the empty path. No spatial symmetry of the graph is used. -/

noncomputable section
open scoped Classical
open SimpleGraph
namespace PercolationIR.FirstEdgeFinite

section Product
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- One independent bit for every label. -/
abbrev Config (E : Type*) := E → Bool

def factor (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

def mass (p : ℝ) (ω : Config E) : ℝ := ∏ i, factor p (ω i)

def prob (p : ℝ) (A : Config E → Prop) : ℝ :=
  ∑ ω : Config E, if A ω then mass p ω else 0

omit [DecidableEq E] in
theorem mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ω : Config E) :
    0 ≤ mass p ω := by
  apply Finset.prod_nonneg
  intro i _
  unfold factor
  split
  · exact hp
  · exact sub_nonneg.mpr hp'

theorem prob_univ (p : ℝ) : prob p (fun _ : Config E => True) = 1 := by
  have h := Fintype.prod_sum (κ := fun _ : E => Bool) (fun _ b => factor p b)
  simp only [prob, ite_true, mass]
  rw [← h]
  simp [factor]

theorem prob_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (A : Config E → Prop) :
    0 ≤ prob p A := by
  apply Finset.sum_nonneg
  intro ω _
  split <;> first | exact mass_nonneg hp hp' ω | exact le_rfl

theorem prob_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {A B : Config E → Prop}
    (h : ∀ ω, A ω → B ω) : prob p A ≤ prob p B := by
  apply Finset.sum_le_sum
  intro ω _
  by_cases hω : A ω
  · rw [ite_eq_left hω, ite_eq_left (h ω hω)]
  · rw [ite_eq_right hω]
    split <;> first | exact mass_nonneg hp hp' ω | exact le_rfl

/-- Boole's inequality for a finite cover of an event. No disjointness is needed. -/
theorem prob_cover {ι : Type*} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : Finset ι) (A : Config E → Prop) (B : ι → Config E → Prop)
    (cover : ∀ ω, A ω → ∃ i ∈ s, B i ω) : prob p A ≤ ∑ i ∈ s, prob p (B i) := by
  unfold prob
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_le_sum
  intro ω _
  have hn : ∀ i ∈ s, 0 ≤ (if B i ω then mass p ω else 0) :=
    fun _ _ => by split <;> first | exact mass_nonneg hp hp' ω | exact le_rfl
  by_cases hω : A ω
  · obtain ⟨i, hi, hiω⟩ := cover ω hω
    rw [ite_eq_left hω]
    simpa only [ite_eq_left hiω] using Finset.single_le_sum hn hi
  · rw [ite_eq_right hω]
    exact Finset.sum_nonneg hn

/-- Toggle one bit, exchanging configurations in pairs. -/
def flip (e : E) : Config E ≃ Config E where
  toFun ω i := if i = e then !(ω i) else ω i
  invFun ω i := if i = e then !(ω i) else ω i
  left_inv ω := by funext i; by_cases h : i = e <;> simp [h]
  right_inv ω := by funext i; by_cases h : i = e <;> simp [h]

omit [Fintype E] in
@[simp] theorem flip_same (e : E) (ω : Config E) : flip e ω e = !(ω e) := by
  simp [flip]

omit [Fintype E] in
theorem flip_other {e i : E} (h : i ≠ e) (ω : Config E) : flip e ω i = ω i := by
  simp [flip, h]

/-- The mass with the contribution of `e` removed. -/
def rest (p : ℝ) (e : E) (ω : Config E) : ℝ :=
  ∏ i ∈ Finset.univ.erase e, factor p (ω i)

theorem mass_split (p : ℝ) (e : E) (ω : Config E) :
    mass p ω = factor p (ω e) * rest p e ω :=
  (Finset.mul_prod_erase Finset.univ (fun i => factor p (ω i)) (Finset.mem_univ e)).symm

theorem rest_flip (p : ℝ) (e : E) (ω : Config E) : rest p e (flip e ω) = rest p e ω := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [flip_other (Finset.mem_erase.mp hi).1]

/-- Independence of an open bit and any event invariant under flipping that bit.
The algebraic identity also holds at the degenerate parameters 0 and 1. -/
theorem prob_open_and (p : ℝ) (e : E) (A : Config E → Prop)
    (ha : ∀ ω, A (flip e ω) ↔ A ω) :
    prob p (fun ω => ω e = true ∧ A ω) = p * prob p A := by
  -- Use the same decision procedure as `prob` for the joint event.
  let f (ω : Config E) := @ite ℝ (ω e = true ∧ A ω) (Classical.propDecidable _) (mass p ω) 0
  let g (ω : Config E) := if A ω then mass p ω else 0
  have pair (ω : Config E) : f ω + f (flip e ω) = p * (g ω + g (flip e ω)) := by
    dsimp only [f, g]
    rw [mass_split p e ω, mass_split p e (flip e ω), rest_flip, flip_same]
    by_cases h : A ω <;> cases hb : ω e <;> simp [ha ω, h, factor] <;> ring_nf <;> simp
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun ω _ => pair ω)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    (flip e).sum_comp f, (flip e).sum_comp g] at total
  change (∑ ω, f ω) = p * ∑ ω, g ω
  linarith only [total]

theorem prob_open (p : ℝ) (e : E) : prob p (fun ω => ω e = true) = p := by
  simpa [prob_univ] using prob_open_and p e (fun _ => True) (fun _ => Iff.rfl)

/-- Iteration for a finite set of distinct prescribed open bonds. -/
theorem prob_all_open_and (p : ℝ) (F : Finset E) (A : Config E → Prop)
    (ha : ∀ e ∈ F, ∀ ω, A (flip e ω) ↔ A ω) :
    prob p (fun ω => (∀ e ∈ F, ω e = true) ∧ A ω) = p ^ F.card * prob p A := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert e F he ih =>
    let B (ω : Config E) := (∀ i ∈ F, ω i = true) ∧ A ω
    have hB (ω : Config E) : B (flip e ω) ↔ B ω := by
      unfold B
      refine and_congr ?_ (ha e (Finset.mem_insert_self _ _) ω)
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      have hne : i ≠ e := fun h => he (h ▸ hi)
      rw [flip_other hne]
    have hF := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hsplit : (fun ω : Config E => (∀ i ∈ insert e F, ω i = true) ∧ A ω) =
        (fun ω => ω e = true ∧ B ω) := by
      funext ω
      simp only [B, Finset.forall_mem_insert, and_assoc]
    rw [hsplit, prob_open_and p e B hB, Finset.card_insert_of_notMem he, pow_succ']
    change p * prob p B = _
    exact (congrArg (p * ·) hF).trans (mul_assoc _ _ _).symm

end Product

section Graph
variable {V : Type*}

/-- The random open graph. Reversing orientation reads the very same bit. -/
def openGraph (G : SimpleGraph V) (ω : Config (Sym2 V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ω s(x, y) = true
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- Extract a first bond from a simple path. The tail avoids that bond in both
orientations. Conversely, prepend the open first bond to a surviving walk. -/
theorem reachable_first_edge (H : SimpleGraph V) {x t : V} (hne : x ≠ t) :
    H.Reachable x t ↔ ∃ y, H.Adj x y ∧ (H.deleteEdges {s(x, y)}).Reachable y t := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := h.exists_isPath
    cases w with
    | nil => exact (hne rfl).elim
    | cons hxy tail =>
      exact ⟨_, hxy, reachable_deleteEdges_iff_exists_walk.mpr
        ⟨tail, ((Walk.isTrail_cons hxy tail).mp hw.isTrail).2⟩⟩
  · rintro ⟨y, hxy, ht⟩
    exact hxy.reachable.trans (ht.mono (deleteEdges_le _))

/-- Percolating after deterministic edge deletion is the same as deleting the
edges from the open graph. This couples both graphs on the same sample space. -/
theorem openGraph_delete (G : SimpleGraph V) (S : Set (Sym2 V)) (ω : Config (Sym2 V)) :
    openGraph (G.deleteEdges S) ω = (openGraph G ω).deleteEdges S := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  simp only [openGraph, deleteEdges_adj]
  exact and_right_comm

/-- An open path is a walk in the graph of open bonds. -/
def conn (G : SimpleGraph V) (x t : V) (ω : Config (Sym2 V)) : Prop :=
  (openGraph G ω).Reachable x t

/-- Equality of events, with a union over the possible first neighbours. -/
theorem conn_first_edge (G : SimpleGraph V) {x t : V} (hne : x ≠ t)
    (ω : Config (Sym2 V)) :
    conn G x t ω ↔ ∃ y, G.Adj x y ∧ ω s(x, y) = true ∧
      conn (G.deleteEdges {s(x, y)}) y t ω := by
  unfold conn
  rw [reachable_first_edge _ hne]
  simp only [openGraph_delete]
  exact exists_congr fun _ => and_assoc

/-- A simple path leaves `x` only once. The entire star of `x` can be
removed for the tail. For `x ≠ t` neither endpoint of the tail is `x`. -/
theorem conn_first_star (G : SimpleGraph V) {x t : V} (hne : x ≠ t)
    (ω : Config (Sym2 V)) :
    conn G x t ω ↔ ∃ y, G.Adj x y ∧ ω s(x, y) = true ∧
      conn (G.deleteEdges (G.incidenceSet x)) y t ω := by
  unfold conn
  simp only [openGraph_delete]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := h.exists_isPath
    cases w with
    | nil => exact (hne rfl).elim
    | cons hxy tail =>
      have hx := ((Walk.cons_isPath_iff hxy tail).mp hw).2
      refine ⟨_, hxy.1, hxy.2, ⟨tail.transfer _ ?_⟩⟩
      intro e he
      rw [edgeSet_deleteEdges]
      exact ⟨tail.edges_subset_edgeSet he, fun hinc =>
        hx (Walk.mem_support_of_mem_edges he hinc.2)⟩
  · rintro ⟨y, hxy, hop, ht⟩
    have h : (openGraph G ω).Adj x y := ⟨hxy, hop⟩
    exact h.reachable.trans (ht.mono (deleteEdges_le _))

variable [DecidableEq V]

/-- The excluded bit cannot affect the random graph used for the tail. -/
theorem openGraph_flip_delete (G : SimpleGraph V) (S : Set (Sym2 V)) {e : Sym2 V}
    (he : e ∈ S) (ω : Config (Sym2 V)) :
    openGraph (G.deleteEdges S) (flip e ω) = openGraph (G.deleteEdges S) ω := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  change ((G.deleteEdges S).Adj x y ∧ flip e ω s(x, y) = true) ↔
    ((G.deleteEdges S).Adj x y ∧ ω s(x, y) = true)
  by_cases h : s(x, y) = e
  · have hn : ¬ (G.deleteEdges S).Adj x y := fun a =>
      (deleteEdges_adj.mp a).2 (h.symm ▸ he)
    simp only [hn, false_and]
  · rw [flip_other h]

variable [Fintype V]

/-- Finite-volume two-point function, including the trivial path. -/
def tau (G : SimpleGraph V) (p : ℝ) (x t : V) : ℝ := prob p (conn G x t)

theorem tau_self (G : SimpleGraph V) (p : ℝ) (x : V) : tau G p x x = 1 := by
  unfold tau
  have h : conn G x x = fun _ => True := by
    funext ω
    exact propext (iff_true_intro (Reachable.refl _))
  rw [h, prob_univ]

/-- Exact factorization for an arbitrary deleted family containing the tested bond. -/
theorem prob_open_conn_delete (G : SimpleGraph V) (p : ℝ) (S : Set (Sym2 V))
    {e : Sym2 V} (he : e ∈ S) (y t : V) :
    prob p (fun ω => ω e = true ∧ conn (G.deleteEdges S) y t ω) =
      p * tau (G.deleteEdges S) p y t := by
  apply prob_open_and
  intro ω
  unfold conn
  rw [openGraph_flip_delete G S he]

/-- A prefix with distinct edge set `F` costs exactly `p ^ F.card` when
its continuation is tested after removing all of `F`. -/
theorem prob_all_open_conn_delete (G : SimpleGraph V) (p : ℝ) (F : Finset (Sym2 V))
    (y t : V) :
    prob p (fun ω => (∀ e ∈ F, ω e = true) ∧ conn (G.deleteEdges ↑F) y t ω) =
      p ^ F.card * tau (G.deleteEdges ↑F) p y t := by
  apply prob_all_open_and
  intro e he ω
  unfold conn
  rw [openGraph_flip_delete G (↑F) (e := e) he]

theorem tau_delete_le (G : SimpleGraph V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (S : Set (Sym2 V)) (y t : V) : tau (G.deleteEdges S) p y t ≤ tau G p y t := by
  apply prob_mono hp hp'
  intro ω h
  unfold conn at *
  rw [openGraph_delete] at h
  exact h.mono (deleteEdges_le _)

/-- First-edge bound for the cavity graph where the starting vertex is isolated. -/
theorem first_edge_star (G : SimpleGraph V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {x t : V} (hne : x ≠ t) :
    tau G p x t ≤ p * ∑ y ∈ G.neighborFinset x, tau (G.deleteEdges (G.incidenceSet x)) p y t := by
  let B (y : V) (ω : Config (Sym2 V)) :=
    ω s(x, y) = true ∧ conn (G.deleteEdges (G.incidenceSet x)) y t ω
  have cover (ω : Config (Sym2 V)) (h : conn G x t ω) : ∃ y ∈ G.neighborFinset x, B y ω := by
    obtain ⟨y, hxy, hy⟩ := (conn_first_star G hne ω).mp h
    exact ⟨y, (G.mem_neighborFinset x y).mpr hxy, hy⟩
  refine (prob_cover hp hp' _ _ B cover).trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  have he : s(x, y) ∈ G.incidenceSet x :=
    G.mk'_mem_incidenceSet_left_iff.mpr ((G.mem_neighborFinset x y).mp hy)
  exact prob_open_conn_delete G p (G.incidenceSet x) he y t

/-- First-edge union bound, still keeping the deleted bond in the tail graph. -/
theorem first_edge_deleted (G : SimpleGraph V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {x t : V} (hne : x ≠ t) :
    tau G p x t ≤ p * ∑ y ∈ G.neighborFinset x, tau (G.deleteEdges {s(x, y)}) p y t := by
  let B (y : V) (ω : Config (Sym2 V)) :=
    ω s(x, y) = true ∧ conn (G.deleteEdges {s(x, y)}) y t ω
  have cover (ω : Config (Sym2 V)) (h : conn G x t ω) : ∃ y ∈ G.neighborFinset x, B y ω := by
    obtain ⟨y, hxy, hy⟩ := (conn_first_edge G hne ω).mp h
    exact ⟨y, (G.mem_neighborFinset x y).mpr hxy, hy⟩
  refine (prob_cover hp hp' _ _ B cover).trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact prob_open_conn_delete G p {s(x, y)} (Set.mem_singleton _) y t

/-- The usual first-edge inequality for independent Bernoulli bonds. -/
theorem first_edge (G : SimpleGraph V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {x t : V} (hne : x ≠ t) :
    tau G p x t ≤ p * ∑ y ∈ G.neighborFinset x, tau G p y t := by
  refine (first_edge_deleted G hp hp' hne).trans (mul_le_mul_of_nonneg_left ?_ hp)
  exact Finset.sum_le_sum (fun y _ => tau_delete_le G hp hp' _ y t)

/-- Remove the diagonal from the two-point kernel. -/
def offDiag (G : SimpleGraph V) (p : ℝ) (x t : V) : ℝ :=
  tau G p x t - if x = t then 1 else 0

/-- The majorant is also zero on the diagonal. The subtracted neighbour sum
is the finite-graph version of the nearest-neighbour correction. -/
theorem first_edge_offDiag (G : SimpleGraph V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (x t : V) :
    offDiag G p x t ≤ p * ((∑ y ∈ G.neighborFinset x, tau G p y t) -
      if x = t then ∑ y ∈ G.neighborFinset x, tau G p y x else 0) := by
  by_cases h : x = t
  · subst t
    simp [offDiag, tau_self]
  · simpa [offDiag, h] using first_edge G hp hp' h

/-- Pair the corrected first-edge inequality with an arbitrary nonnegative
weight. The correction is the full `t = x` term, with no regularity or
translation-invariance assumption on `G`. -/
theorem first_edge_weighted (G : SimpleGraph V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (x : V) (w : V → ℝ) (hw : ∀ t, 0 ≤ w t) :
    ∑ t, offDiag G p x t * w t ≤
      p * ((∑ y ∈ G.neighborFinset x, ∑ t, tau G p y t * w t) -
        (∑ y ∈ G.neighborFinset x, tau G p y x) * w x) := by
  calc
    _ ≤ ∑ t, p * ((∑ y ∈ G.neighborFinset x, tau G p y t) -
          if x = t then ∑ y ∈ G.neighborFinset x, tau G p y x else 0) * w t := by
        exact Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_right (first_edge_offDiag G hp hp' x t) (hw t)
    _ = _ := by
        simp only [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [Finset.sum_comm (s := G.neighborFinset x)]
        simp only [Finset.sum_mul]

end Graph
end PercolationIR.FirstEdgeFinite
