import PercolationIR.BoxExhaustion
import PercolationIR.RussoBridge

/-! # Closed pivots for hitting a target set

The safe set is determined by the original configuration. An exit is oriented
from a safe endpoint to an endpoint connected to the target. This fixes both the orientation
of the bond and the index in the sum over safe sets. No target is counted:
we only test existence of a connection to the target set.
-/

noncomputable section
open scoped Classical
open SimpleGraph
namespace PercolationIR.SharpPivot
open FirstEdgeFinite FiniteRusso BoxExhaustion PivotalBridge RussoBridge

variable {V : Type*}

def hit (G : SimpleGraph V) (a : V) (B : Set V) (ω : Config (Sym2 V)) : Prop :=
  ∃ t ∈ B, conn G a t ω

def safe (G : SimpleGraph V) (B : Set V) (ω : Config (Sym2 V)) : Set V :=
  {v | ¬ hit G v B ω}

def inside (G : SimpleGraph V) (S : Set V) (a b : V) (ω : Config (Sym2 V)) : Prop :=
  ω ∈ boxEvent G S a b

/-- The direction of a prospective exit, tested before opening the edge. -/
def directed (G : SimpleGraph V) (a : V) (B : Set V) (b y : V)
    (ω : Config (Sym2 V)) : Prop :=
  inside G (safe G B ω) a b ω ∧ y ∉ safe G B ω

section Events
variable {G : SimpleGraph V} {a b y : V} {B S : Set V} {ω : Config (Sym2 V)}

theorem safe_disjoint (G : SimpleGraph V) (B : Set V) (ω : Config (Sym2 V)) :
    Disjoint (safe G B ω) B :=
  Set.disjoint_left.mpr fun v hv hvB => hv ⟨v, hvB, Reachable.refl v⟩

theorem inside_endpoints (h : inside G S a b ω) : a ∈ S ∧ b ∈ S := by
  obtain ⟨ha, hb, _⟩ := h
  exact ⟨ha, hb⟩

/-- Every vertex on an open walk starting at a safe root is safe. -/
theorem inside_safe (ha : a ∈ safe G B ω) (h : conn G a b ω) :
    inside G (safe G B ω) a b ω := by
  obtain ⟨w⟩ := h
  have hw (v : V) (hv : v ∈ w.support) : v ∈ safe G B ω := by
    rintro ⟨t, ht, hvt⟩
    exact ha ⟨t, ht, Reachable.trans ⟨w.takeUntil v hv⟩ hvt⟩
  exact ⟨ha, hw b w.end_mem_support, ⟨w.induce (safe G B ω) hw⟩⟩

theorem directed_exclusive (h : directed G a B b y ω) : ¬ directed G a B y b ω :=
  fun h' => h.2 (inside_endpoints h'.1).2

variable [DecidableEq V]

/-- A closed pivot for the union event, with no choice of target in its definition. -/
def closedPivot (G : SimpleGraph V) (a : V) (B : Set V) (e : Sym2 V)
    (ω : Config (Sym2 V)) : Prop :=
  ω e = false ∧ ¬ hit G a B ω ∧ hit G a B (forceOpen e ω)

theorem closedPivot_of_exit (hs : safe G B ω = S) (ha : a ∈ S)
    (hab : inside G S a b ω) (hby : G.Adj b y) (hy : y ∉ S) :
    closedPivot G a B s(b,y) ω := by
  subst S
  have hn : ¬ hit G a B ω := ha
  obtain ⟨t, ht, hyt⟩ := not_not.mp (show ¬ ¬ hit G y B ω from hy)
  have hor : oriented G a t b y ω :=
    ⟨boxEvent_subset G _ a b hab, hyt, fun h => hn ⟨t, ht, h⟩⟩
  exact ⟨oriented_closed hby hor, hn, t, ht,
    ((gain_iff_oriented hby a t ω).mpr (.inl hor)).1⟩

/-- Conversely, any closed pivot has a unique direction relative to `safe`. -/
theorem closedPivot_iff_directed (hby : G.Adj b y) :
    closedPivot G a B s(b,y) ω ↔ directed G a B b y ω ∨ directed G a B y b ω := by
  constructor
  · rintro ⟨_, hn, t, ht, hat⟩
    rcases (gain_iff_oriented hby a t ω).mp ⟨hat, fun h => hn ⟨t, ht, h⟩⟩ with h | h
    · exact .inl ⟨inside_safe hn h.1, fun hy => hy ⟨t, ht, h.2.1⟩⟩
    · exact .inr ⟨inside_safe hn h.1, fun hb => hb ⟨t, ht, h.2.1⟩⟩
  · rintro (h | h)
    · exact closedPivot_of_exit rfl (inside_endpoints h.1).1 h.1 hby h.2
    · rw [Sym2.eq_swap]
      exact closedPivot_of_exit rfl (inside_endpoints h.1).1 h.1 hby.symm h.2

end Events

section Russo
variable [DecidableEq V]

/-- The closed gain of the hitting indicator counts one pivot even when
opening the edge connects the root to several targets. -/
theorem closedGain_hit (G : SimpleGraph V) (a : V) (B : Set V)
    (e : Sym2 V) (ω : Config (Sym2 V)) :
    closedGain e (fun η => if hit G a B η then 1 else 0) ω =
      if closedPivot G a B e ω then 1 else 0 := by
  by_cases h : hit G a B ω
  · have ho : hit G a B (forceOpen e ω) := by
      obtain ⟨t, ht, hat⟩ := h
      exact ⟨t, ht, Reachable.mono (openGraph_le_forceOpen G e ω) hat⟩
    simp [closedGain, closedPivot, h, ho]
  · by_cases hc : ω e = false <;> simp [closedGain, closedPivot, h, hc]

variable [Fintype V]

/-- Polynomial identity, including both endpoints of the probability interval. -/
theorem russo_hit_closed (G : SimpleGraph V) (a : V) (B : Set V) (p : ℝ) :
    (1 - p) * deriv (fun r => prob r (hit G a B)) p =
      ∑ e ∈ G.edgeFinset, prob p (closedPivot G a B e) := by
  let F (ω : Config (Sym2 V)) : ℝ := if hit G a B ω then 1 else 0
  let H (K : SimpleGraph V) : ℝ := if ∃ t ∈ B, K.Reachable a t then 1 else 0
  have hF : (fun ω => H (openGraph G ω)) = F := by
    funext ω
    by_cases ht : ∃ t ∈ B, (openGraph G ω).Reachable a t <;> simp [H, F, hit, conn, ht]
  have h := russo_graph_closed G p H
  rw [hF] at h
  have he : (fun r => expect r F) = (fun r => prob r (hit G a B)) :=
    funext fun r => expect_indicator r (hit G a B)
  rw [← he, h]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show closedGain e F = (fun ω => if closedPivot G a B e ω then 1 else 0) from
    funext (closedGain_hit G a B e)]
  exact expect_indicator p _

theorem prob_closedPivot {G : SimpleGraph V} {b y : V} (hby : G.Adj b y)
    (a : V) (B : Set V) (p : ℝ) :
    prob p (closedPivot G a B s(b,y)) =
      prob p (directed G a B b y) + prob p (directed G a B y b) := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : directed G a B b y ω
  · simp [closedPivot_iff_directed hby, h, directed_exclusive h]
  · simp [closedPivot_iff_directed hby, h]

theorem russo_hit_directed (G : SimpleGraph V) (a : V) (B : Set V) (p : ℝ) :
    (1 - p) * deriv (fun r => prob r (hit G a B)) p =
      ∑ e ∈ arcs G, prob p (directed G a B e.1 e.2) := by
  rw [russo_hit_closed]
  exact sum_over_arcs G _ _ fun _ _ h => prob_closedPivot h a B p

/-- Partition by the unique safe set, retaining the joint event for
subsequent use of independence. -/
theorem prob_directed_sum (G : SimpleGraph V) (a : V) (B : Set V) (b y : V) (p : ℝ) :
    prob p (directed G a B b y) = ∑ S : Set V,
      if b ∈ S ∧ y ∉ S then prob p (fun ω => safe G B ω = S ∧ inside G S a b ω) else 0 := by
  simp only [prob, Finset.ite_sum_zero]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Set V)))]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (safe G B ω)]
  · by_cases h : inside G (safe G B ω) a b ω
    · simp [directed, h, (inside_endpoints h).2]
    · simp [directed, h]
  · intro S _ hS
    simp [Ne.symm hS]
  · simp

end Russo

section Decomposition
variable [Fintype V]

/-- Ordered pairs with the first endpoint in `S` and the second outside. -/
def boundary (G : SimpleGraph V) (S : Set V) : Finset (V × V) :=
  (arcs G).filter fun e => e.1 ∈ S ∧ e.2 ∉ S

theorem mem_boundary (G : SimpleGraph V) (S : Set V) (e : V × V) :
    e ∈ boundary G S ↔ G.Adj e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∉ S := by
  simp only [boundary, Finset.mem_filter, mem_arcs]

def admissible (a : V) (B : Set V) : Finset (Set V) :=
  Finset.univ.filter fun S => a ∈ S ∧ Disjoint S B

theorem mem_admissible (a : V) (B S : Set V) :
    S ∈ admissible a B ↔ a ∈ S ∧ Disjoint S B := by
  simp [admissible]

variable [DecidableEq V]

/-- Exact finite-volume Duminil-Copin–Tassion decomposition before factorization. -/
theorem russo_hit_sum (G : SimpleGraph V) (a : V) (B : Set V) (p : ℝ) :
    (1 - p) * deriv (fun r => prob r (hit G a B)) p =
      ∑ S : Set V, ∑ e ∈ (arcs G).filter (fun e => e.1 ∈ S ∧ e.2 ∉ S),
        prob p (fun ω => safe G B ω = S ∧ inside G S a e.1 ω) := by
  rw [russo_hit_directed]
  simp only [prob_directed_sum, Finset.sum_filter]
  rw [Finset.sum_comm]

/-- The only nonzero terms have a safe root and all targets outside `S`. -/
theorem russo_hit_admissible (G : SimpleGraph V) (a : V) (B : Set V) (p : ℝ) :
    (1 - p) * deriv (fun r => prob r (hit G a B)) p =
      ∑ S ∈ admissible a B, ∑ e ∈ boundary G S,
        prob p (fun ω => safe G B ω = S ∧ inside G S a e.1 ω) := by
  rw [russo_hit_sum]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro S _ hS
  refine Finset.sum_eq_zero fun e _ => ?_
  unfold prob
  refine Finset.sum_eq_zero fun ω _ => ite_eq_right ?_
  rintro ⟨hs, hi⟩
  exact hS ((mem_admissible a B S).mpr ⟨(inside_endpoints hi).1, hs ▸ safe_disjoint G B ω⟩)

end Decomposition
end PercolationIR.SharpPivot
