import PercolationIR.SeedBonferroni
import PercolationIR.BoxExhaustion

/-! Unique successful first edges in a finite Bernoulli graph.
The correction uses ordered pairs on a single sample of the deleted graph. -/
noncomputable section
open scoped Classical
open SimpleGraph
namespace PercolationIR.UniqueEntrance
open FirstEdgeFinite BoxExhaustion
variable {V : Type*} {G H : SimpleGraph V} {r t a b : V} {ω : Config (Sym2 V)}

def success (G : SimpleGraph V) (r t a : V) (ω : Config (Sym2 V)) : Prop :=
  G.Adj r a ∧ ω s(r,a) = true ∧ conn (G.deleteEdges (G.incidenceSet r)) a t ω

def onlyVia (G : SimpleGraph V) (r t a : V) (ω : Config (Sym2 V)) : Prop :=
  success G r t a ω ∧ ∀ b, success G r t b ω → b = a

def cut (G : SimpleGraph V) (r a : V) := G.deleteEdges {s(r,a)}
def removeTwo (G : SimpleGraph V) (a b : V) := (G.deleteIncidenceSet a).deleteIncidenceSet b

theorem success_mono (hle : H ≤ G) (h : success H r t a ω) : success G r t a ω := by
  refine ⟨hle h.1, h.2.1, Reachable.mono ?_ h.2.2⟩
  intro u v he
  obtain ⟨hu, hn⟩ := deleteIncidenceSet_adj.mp he.1
  exact ⟨deleteIncidenceSet_adj.mpr ⟨hle hu, hn⟩, he.2⟩

theorem success_cut_iff : success (cut G r a) r t b ω ↔ success G r t b ω ∧ b ≠ a := by
  constructor
  · intro h
    refine ⟨success_mono (deleteEdges_le _) h, ?_⟩
    rintro rfl
    exact (deleteEdges_adj.mp h.1).2 rfl
  · rintro ⟨⟨hb,ho,ht⟩,hne⟩
    refine ⟨deleteEdges_adj.mpr ⟨hb, ?_⟩, ho, Reachable.mono ?_ ht⟩
    · intro he
      rcases Sym2.eq_iff.mp (show s(r,b) = s(r,a) from he) with h | h
      · exact hne h.2
      · exact hb.ne h.2.symm
    intro u v he
    obtain ⟨hu, hn, hv⟩ := deleteIncidenceSet_adj.mp he.1
    refine ⟨deleteIncidenceSet_adj.mpr ⟨deleteEdges_adj.mpr ⟨hu, ?_⟩, hn, hv⟩, he.2⟩
    intro h
    exact (Sym2.eq_iff.mp (show s(u,v) = s(r,a) from h)).elim (fun q => hn q.1) (fun q => hv q.2)

theorem success_ne (h : success G r t a ω) : r ≠ t := by
  rintro rfl
  obtain ⟨y,hy,_⟩ := (conn_first_edge _ h.1.ne ω).mp (Reachable.symm h.2.2)
  exact (deleteIncidenceSet_adj.mp hy).2.1 rfl

theorem onlyVia_iff : onlyVia G r t a ω ↔ conn G r t ω ∧ ¬ conn (cut G r a) r t ω := by
  by_cases h : r = t
  · subst t
    exact iff_of_false (fun hu => success_ne hu.1 rfl) (fun hu => hu.2 Reachable.rfl)
  have hc (J : SimpleGraph V) : conn J r t ω ↔ ∃ y, success J r t y ω := conn_first_star J h ω
  rw [hc,hc]
  constructor
  · rintro ⟨ha,hu⟩
    refine ⟨⟨a,ha⟩, ?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨hg,hn⟩ := success_cut_iff.mp hy
    exact hn (hu y hg)
  · rintro ⟨⟨y,hy⟩,hn⟩
    have hu (b : V) (hb : success G r t b ω) : b = a :=
      Classical.byContradiction fun hne => hn ⟨b, success_cut_iff.mpr ⟨hb,hne⟩⟩
    exact ⟨hu y hy ▸ hy,hu⟩

variable [DecidableEq V] [Fintype V] {p : ℝ}

theorem prob_onlyVia (G : SimpleGraph V) (p : ℝ) (r t a : V) :
    prob p (onlyVia G r t a) = tau G p r t - tau (cut G r a) p r t := by
  unfold tau prob
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hm : conn (cut G r a) r t ω → conn G r t ω := fun h =>
    h.mono (show openGraph (cut G r a) ω ≤ openGraph G ω from
      fun _ _ he => ⟨(deleteEdges_adj.mp he.1).1, he.2⟩)
  by_cases h : conn (cut G r a) r t ω
  · simp [onlyVia_iff,h,hm h]
  · simp [onlyVia_iff,h]

theorem prob_two_success (p : ℝ) (ha : G.Adj r a) (hb : G.Adj r b) (hab : a ≠ b) (t : V) :
    prob p (fun ω => success G r t a ω ∧ success G r t b ω) =
    p^2 * prob p (fun ω => conn (G.deleteEdges (G.incidenceSet r)) a t ω ∧
      conn (G.deleteEdges (G.incidenceSet r)) b t ω) := by
  have hn : s(r,a) ≠ s(r,b) := fun h =>
    (Sym2.eq_iff.mp h).elim (fun h' => hab h'.2) (fun h' => ha.ne h'.2.symm)
  let A := fun ω => conn (G.deleteEdges (G.incidenceSet r)) a t ω ∧
    conn (G.deleteEdges (G.incidenceSet r)) b t ω
  have hf (e : Sym2 V) (he : e ∈ G.incidenceSet r) (ω : Config (Sym2 V)) : A (flip e ω) ↔ A ω := by
    unfold A conn
    rw [openGraph_flip_delete G _ he]
  have h := prob_open_and p s(r,a) (fun ω => ω s(r,b) = true ∧ A ω) (fun ω => by
    rw [flip_other hn.symm, hf _ ((G.mem_incidenceSet _ _).mpr ha)])
  rw [prob_open_and p _ A (hf _ ((G.mem_incidenceSet _ _).mpr hb)), ← mul_assoc, ← sq] at h
  refine Eq.trans ?_ h
  apply congrArg (prob p)
  funext ω
  simp only [success,ha,hb,true_and,A]
  exact propext (and_assoc.trans (and_congr_right fun _ => and_left_comm))

def pairs (G : SimpleGraph V) (p : ℝ) (r t : V) : ℝ :=
  ∑ yz ∈ (G.neighborFinset r).offDiag, prob p (fun ω =>
    conn (G.deleteEdges (G.incidenceSet r)) yz.1 t ω ∧
    conn (G.deleteEdges (G.incidenceSet r)) yz.2 t ω)

/-- Every connected non-root target either has a unique entrance or at
least two ordered pairs of distinct entrances. -/
theorem unique_lower (hp : 0 ≤ p) (hp' : p ≤ 1) (G : SimpleGraph V) (hne : r ≠ t) :
    tau G p r t ≤ (∑ y ∈ G.neighborFinset r, prob p (onlyVia G r t y)) +
      p^2/2 * pairs G p r t := by
  let D := G.neighborFinset r
  let P (yz : V × V) (ω : Config (Sym2 V)) := success G r t yz.1 ω ∧ success G r t yz.2 ω
  have eq : p^2/2 * pairs G p r t = (∑ yz ∈ D.offDiag, prob p (P yz)) / 2 := by
    unfold pairs
    rw [div_mul_eq_mul_div, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun yz hyz => ?_
    obtain ⟨hy,hz,hn⟩ := Finset.mem_offDiag.mp hyz
    exact (prob_two_success p ((G.mem_neighborFinset r _).mp hy)
      ((G.mem_neighborFinset r _).mp hz) hn t).symm
  rw [eq]
  unfold tau prob
  rw [Finset.sum_comm (s := G.neighborFinset r), Finset.sum_comm (s := D.offDiag),
    Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  let U (y : V) : ℝ := @ite ℝ (onlyVia G r t y ω) (Classical.propDecidable _) (mass p ω) 0
  let Q (yz : V × V) : ℝ := @ite ℝ (P yz ω) (Classical.propDecidable _) (mass p ω) 0
  have hm := mass_nonneg hp hp' ω
  have un (y : V) (_ : y ∈ D) : 0 ≤ U y := by unfold U; split <;> first | exact hm | exact le_rfl
  have qn (yz : V × V) (_ : yz ∈ D.offDiag) : 0 ≤ Q yz := by
    unfold Q; split <;> first | exact hm | exact le_rfl
  have hu := Finset.sum_nonneg un
  have hq := Finset.sum_nonneg qn
  change @ite ℝ (conn G r t ω) (Classical.propDecidable _) (mass p ω) 0 ≤ (∑ y ∈ D, U y) + (∑ yz ∈ D.offDiag, Q yz) / 2
  by_cases hc : conn G r t ω
  · simp only [ite_eq_left hc]
    obtain ⟨y,hy⟩ := (show ∃ y, success G r t y ω from (conn_first_star G hne ω).mp hc)
    have hyD : y ∈ D := (G.mem_neighborFinset r y).mpr hy.1
    by_cases h : ∀ z, success G r t z ω → z = y
    · have hs := Finset.single_le_sum un hyD
      rw [show U y = mass p ω from ite_eq_left (show onlyVia G r t y ω from ⟨hy,h⟩)] at hs
      linarith only [hs,hq]
    · push Not at h
      obtain ⟨z,hz,hne'⟩ := h
      have hzD : z ∈ D := (G.mem_neighborFinset r z).mpr hz.1
      have hsub : {(y,z),(z,y)} ⊆ D.offDiag := by
        intro e he
        rcases Finset.mem_insert.mp he with h | h
        · subst e; exact Finset.mem_offDiag.mpr ⟨hyD,hzD,hne'.symm⟩
        · rw [Finset.mem_singleton.mp h]; exact Finset.mem_offDiag.mpr ⟨hzD,hyD,hne'⟩
      have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := Q) hsub (fun i hi _ => qn i hi)
      rw [Finset.sum_pair (show (y,z) ≠ (z,y) from fun e => hne' (congrArg Prod.snd e)),
        show Q (y,z) = mass p ω from ite_eq_left (show P (y,z) ω from ⟨hy,hz⟩),
        show Q (z,y) = mass p ω from ite_eq_left (show P (z,y) ω from ⟨hz,hy⟩)] at hs
      linarith only [hu,hs]
  · simp only [ite_eq_right hc]
    linarith only [hu,hq]

/-- Losing the two specified entrances is a lower bound even for a subgraph
with further deletions. This comparison includes the target `r`. -/
theorem lose_two (hp : 0 ≤ p) (hp' : p ≤ 1) (hle : H ≤ G)
    (ha : ¬ H.Adj r a) (hb : ¬ H.Adj r b) (hab : a ≠ b) (t : V) :
    prob p (onlyVia G r t a) + prob p (onlyVia G r t b) ≤ tau G p r t - tau H p r t := by
  unfold tau prob
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hm := mass_nonneg hp hp' ω
  have dis (y : V) (hy : ¬ H.Adj r y) (hu : onlyVia G r t y ω) : ¬ conn H r t ω := by
    intro hc
    obtain ⟨z,hz⟩ := (show ∃ z, success H r t z ω from (conn_first_star H (success_ne hu.1) ω).mp hc)
    exact hy (hu.2 z (success_mono hle hz) ▸ hz.1)
  by_cases hu : onlyVia G r t a ω
  · have hv : ¬ onlyVia G r t b ω := fun hv => hab (hv.2 a hu.1)
    simp [hu,hv,dis a ha hu,(onlyVia_iff.mp hu).1]
  by_cases hv : onlyVia G r t b ω
  · simp [hu,hv,dis b hb hv,(onlyVia_iff.mp hv).1]
  by_cases hh : conn H r t ω
  · have hg : conn G r t ω := hh.mono (show openGraph H ω ≤ openGraph G ω from
      fun _ _ h => ⟨hle h.1,h.2⟩)
    simp [hu,hv,hh,hg]
  · simp only [ite_eq_right hu, ite_eq_right hv, ite_eq_right hh, add_zero, sub_zero]
    split <;> first | exact hm | exact le_rfl

def volume (G : SimpleGraph V) (p : ℝ) (r : V) := ∑ t, tau G p r t

def directional (G : SimpleGraph V) (p : ℝ) (r a : V) := ∑ t, prob p (onlyVia G r t a)

def totalPairs (G : SimpleGraph V) (p : ℝ) (r : V) :=
  ∑ t ∈ Finset.univ.erase r, pairs G p r t

theorem directional_eq (G : SimpleGraph V) (p : ℝ) (r a : V) :
    directional G p r a = volume G p r - volume (cut G r a) p r := by
  simp only [directional, prob_onlyVia, Finset.sum_sub_distrib, volume]

theorem sum_unique (hp : 0 ≤ p) (hp' : p ≤ 1) (G : SimpleGraph V) (r : V) :
    volume G p r - 1 - p^2/2 * totalPairs G p r ≤
      ∑ y ∈ G.neighborFinset r, directional G p r y := by
  have h := Finset.sum_le_sum (s := Finset.univ.erase r) fun t ht =>
    unique_lower hp hp' G (Finset.mem_erase.mp ht).1.symm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at h
  have ht := Finset.sum_erase_add Finset.univ (tau G p r) (Finset.mem_univ r)
  rw [tau_self] at ht
  unfold volume totalPairs
  rw [← ht, add_sub_cancel_right, sub_le_iff_le_add]
  refine h.trans (add_le_add ?_ le_rfl)
  refine Finset.sum_le_sum fun y _ => ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    (fun _ _ _ => prob_nonneg hp hp' _)

theorem sum_lose_two (hp : 0 ≤ p) (hp' : p ≤ 1) (hle : H ≤ G)
    (ha : ¬ H.Adj r a) (hb : ¬ H.Adj r b) (hab : a ≠ b) :
    directional G p r a + directional G p r b ≤ volume G p r - volume H p r := by
  unfold directional volume
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun t _ => lose_two hp hp' hle ha hb hab t

theorem volume_equiv (hp : 0 ≤ p) (hp' : p ≤ 1) (σ : Equiv.Perm V)
    (hσ : ∀ u v, G.Adj u v ↔ H.Adj (σ u) (σ v)) (r : V) :
    volume G p r = volume H p (σ r) := by
  unfold volume
  rw [← Equiv.sum_comp σ (tau H p (σ r))]
  refine Finset.sum_congr rfl fun t _ => le_antisymm ?_ ?_
  · exact tau_le_of_injective hp hp' σ σ.injective (fun u v => (hσ u v).mp) r t
  · have hrev : ∀ ⦃u v⦄, H.Adj u v → G.Adj (σ.symm u) (σ.symm v) := by
      intro u v huv
      apply (hσ _ _).mpr
      simpa only [Equiv.apply_symm_apply] using huv
    simpa only [Equiv.symm_apply_apply] using
      tau_le_of_injective hp hp' σ.symm σ.symm.injective hrev (σ r) (σ t)

/-- Root stabilizer transitive on directions. No symmetry fixing the target is assumed. -/
def symmetricAt (G : SimpleGraph V) (r : V) : Prop :=
  ∀ a b, G.Adj r a → G.Adj r b → ∃ σ : Equiv.Perm V, σ r = r ∧ σ a = b ∧
    ∀ u v, G.Adj u v ↔ G.Adj (σ u) (σ v)

theorem directional_eq_of_symmetry (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : symmetricAt G r)
    (ha : G.Adj r a) (hb : G.Adj r b) : directional G p r a = directional G p r b := by
  obtain ⟨σ,hr,he,hσ⟩ := hs a b ha hb
  have hc (u v : V) : (cut G r a).Adj u v ↔ (cut G (σ r) (σ a)).Adj (σ u) (σ v) := by
    simp only [cut,deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff,σ.injective.eq_iff]
    exact and_congr (hσ u v) Iff.rfl
  have h := volume_equiv hp hp' σ hc r
  rw [hr,he] at h
  rw [directional_eq,directional_eq,h]

/-- Exact ordered-pair correction. The comparison graph may delete more than
just the two root bonds. The coefficient is stated with denominators cleared. -/
theorem two_directions (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : symmetricAt G r)
    (ha : G.Adj r a) (hb : G.Adj r b) (hab : a ≠ b)
    (hle : H ≤ G) (ha' : ¬ H.Adj r a) (hb' : ¬ H.Adj r b) :
    2 * (volume G p r - 1 - p^2/2 * totalPairs G p r) ≤
      ((G.neighborFinset r).card : ℝ) * (volume G p r - volume H p r) := by
  have he : (∑ y ∈ G.neighborFinset r, directional G p r y) =
      ((G.neighborFinset r).card : ℝ) * directional G p r a := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun y hy =>
      directional_eq_of_symmetry hp hp' hs ((G.mem_neighborFinset r y).mp hy) ha
  have h := sum_unique hp hp' G r
  rw [he] at h
  have hl := sum_lose_two hp hp' hle ha' hb' hab
  rw [directional_eq_of_symmetry hp hp' hs hb ha] at hl
  have hm := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (G.neighborFinset r).card)
  linarith only [h, hm]

theorem two_neighbours (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : symmetricAt G r)
    (ha : G.Adj r a) (hb : G.Adj r b) (hab : a ≠ b) :
    2 * (volume G p r - 1 - p^2/2 * totalPairs G p r) ≤
      ((G.neighborFinset r).card : ℝ) * (volume G p r - volume (removeTwo G a b) p r) := by
  refine two_directions hp hp' hs ha hb hab ?_ ?_ ?_
  · intro u v h
    exact (deleteIncidenceSet_adj.mp (deleteIncidenceSet_adj.mp h).1).1
  · exact fun h => (deleteIncidenceSet_adj.mp (deleteIncidenceSet_adj.mp h).1).2.2 rfl
  · exact fun h => (deleteIncidenceSet_adj.mp h).2.2 rfl

/-- Largest expected volume at `r` after isolating two distinct neighbours.
No transitivity on ordered pairs is used. -/
def maxTwo (G : SimpleGraph V) (p : ℝ) (r : V) (hd : (G.neighborFinset r).offDiag.Nonempty) :=
  (G.neighborFinset r).offDiag.sup' hd (fun ab => volume (removeTwo G ab.1 ab.2) p r)

theorem max_loss (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : symmetricAt G r)
    (hd : (G.neighborFinset r).offDiag.Nonempty) :
    2 * (volume G p r - 1 - p^2/2 * totalPairs G p r) ≤
      ((G.neighborFinset r).card : ℝ) * (volume G p r - maxTwo G p r hd) := by
  obtain ⟨ab,hab,he⟩ := Finset.exists_mem_eq_sup' hd
    (fun ab => volume (removeTwo G ab.1 ab.2) p r)
  obtain ⟨ha,hb,hn⟩ := Finset.mem_offDiag.mp hab
  rw [maxTwo,he]
  exact two_neighbours hp hp' hs ((G.mem_neighborFinset r _).mp ha)
    ((G.mem_neighborFinset r _).mp hb) hn

theorem volume_pos (hp : 0 ≤ p) (hp' : p ≤ 1) (G : SimpleGraph V) (r : V) :
    0 < volume G p r := by
  have h : tau G p r r ≤ volume G p r := Finset.single_le_sum
    (f := tau G p r) (fun _ _ => prob_nonneg hp hp' _) (Finset.mem_univ r)
  rw [tau_self] at h
  exact zero_lt_one.trans_le h

/-- The second inequality in (1) of `two-neighbour.md`. The only further
estimate used here is the summed joint-probability bound of §2 (`hpair`). -/
theorem single (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : symmetricAt G r)
    (hd : (G.neighborFinset r).offDiag.Nonempty) {S : ℝ}
    (hpair : totalPairs G p r ≤ S * maxTwo G p r hd) :
    maxTwo G p r hd / volume G p r ≤ 1 - 2 / ((G.neighborFinset r).card : ℝ) *
      (1 - (volume G p r)⁻¹ - p^2 * S / 2 * (maxTwo G p r hd / volume G p r)) := by
  have hx := volume_pos hp hp' G r
  have hn : 0 < ((G.neighborFinset r).card : ℝ) := by
    obtain ⟨ab,hab⟩ := hd
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ab.1, (Finset.mem_offDiag.mp hab).1⟩)
  have hl := max_loss hp hp' hs hd
  have hc := mul_le_mul_of_nonneg_left hpair (sq_nonneg p)
  apply (div_le_iff₀ hx).mpr
  rw [sub_mul, one_mul, mul_assoc, sub_mul, sub_mul, one_mul, inv_mul_cancel₀ hx.ne',
    mul_assoc, div_mul_cancel₀ _ hx.ne', le_sub_comm, div_mul_eq_mul_div, div_le_iff₀ hn]
  linarith only [hl,hc]

/-- The root term is exactly zero for each neighbour in the punctured graph. -/
theorem isolated (p : ℝ) (ha : G.Adj r a) : tau (G.deleteIncidenceSet r) p a r = 0 := by
  have hn (ω : Config (Sym2 V)) : ¬ conn (G.deleteIncidenceSet r) a r ω := by
    intro hc
    obtain ⟨_,hy,_⟩ := (conn_first_edge _ ha.ne ω).mp (Reachable.symm hc)
    exact (deleteIncidenceSet_adj.mp hy).2.1 rfl
  simp only [tau, prob, hn, ite_false, Finset.sum_const_zero]

/-- The first Bonferroni estimate, with the same joint correction as `max_loss`.
It is valid without spatial symmetry. -/
theorem sum_star (hp : 0 ≤ p) (hp' : p ≤ 1) (G : SimpleGraph V) (r : V) :
    1 + p * (∑ y ∈ G.neighborFinset r, volume (G.deleteIncidenceSet r) p y) -
      p^2/2 * totalPairs G p r ≤ volume G p r := by
  have h := Finset.sum_le_sum (s := Finset.univ.erase r) fun t _ =>
    SeedBonferroni.first_edge_star_bonferroni G hp hp' r t
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at h
  have he : (∑ y ∈ G.neighborFinset r, ∑ t ∈ Finset.univ.erase r,
      tau (G.deleteEdges (G.incidenceSet r)) p y t) =
      ∑ y ∈ G.neighborFinset r, volume (G.deleteIncidenceSet r) p y := by
    refine Finset.sum_congr rfl fun y hy => ?_
    have ht := Finset.sum_erase_add Finset.univ (tau (G.deleteIncidenceSet r) p y)
      (Finset.mem_univ r)
    rw [isolated p ((G.mem_neighborFinset r y).mp hy), add_zero] at ht
    exact ht
  rw [he] at h
  have ht := Finset.sum_erase_add Finset.univ (tau G p r) (Finset.mem_univ r)
  rw [tau_self] at ht
  unfold totalPairs pairs volume
  rw [← ht, add_comm _ (1 : ℝ), add_sub_assoc]
  exact add_le_add le_rfl h

theorem punctured_eq_of_symmetry (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : symmetricAt G r)
    (ha : G.Adj r a) (hb : G.Adj r b) :
    volume (G.deleteIncidenceSet r) p a = volume (G.deleteIncidenceSet r) p b := by
  obtain ⟨σ,hr,he,hσ⟩ := hs a b ha hb
  have hc (u v : V) : (G.deleteIncidenceSet r).Adj u v ↔
      (G.deleteIncidenceSet (σ r)).Adj (σ u) (σ v) := by
    simp only [deleteIncidenceSet_adj, ne_eq, σ.injective.eq_iff]
    exact and_congr (hσ u v) Iff.rfl
  have h := volume_equiv hp hp' σ hc a
  rwa [hr,he] at h

/-- The first inequality in (1), under precisely the same pair estimate as `single`. -/
theorem star (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : symmetricAt G r) (ha : G.Adj r a)
    (hd : (G.neighborFinset r).offDiag.Nonempty) {S : ℝ}
    (hpair : totalPairs G p r ≤ S * maxTwo G p r hd) :
    (volume G p r)⁻¹ ≤ 1 - ((G.neighborFinset r).card : ℝ) * p *
      (volume (G.deleteIncidenceSet r) p a / volume G p r) +
        p^2 * S / 2 * (maxTwo G p r hd / volume G p r) := by
  have he : (∑ y ∈ G.neighborFinset r, volume (G.deleteIncidenceSet r) p y) =
      ((G.neighborFinset r).card : ℝ) * volume (G.deleteIncidenceSet r) p a := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun y hy =>
      punctured_eq_of_symmetry hp hp' hs ((G.mem_neighborFinset r y).mp hy) ha
  have hx := volume_pos hp hp' G r
  have h := sum_star hp hp' G r
  rw [he] at h
  have hc := mul_le_mul_of_nonneg_left hpair (sq_nonneg p)
  apply (mul_le_mul_iff_left₀ hx).mp
  rw [inv_mul_cancel₀ hx.ne', add_mul, sub_mul, one_mul,
    mul_assoc (_ * p) _ (volume G p r), div_mul_cancel₀ _ hx.ne',
    mul_assoc (p^2 * S / 2) _ (volume G p r), div_mul_cancel₀ _ hx.ne']
  linarith only [h,hc]

end PercolationIR.UniqueEntrance
