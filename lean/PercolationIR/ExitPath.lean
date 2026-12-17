import PercolationIR.PathBK
import PercolationIR.DisjointPaths

/-! # The first exit of an open path and the finite-set bound -/
noncomputable section
open scoped Classical
open SimpleGraph MeasureTheory ProbabilityTheory
namespace PercolationIR.ExitPath
open FirstEdgeFinite BoxExhaustion DisjointPaths FiniteBK ActiveLaw PathBK

section Paths
variable {V : Type*} {G : SimpleGraph V} {S : Set V} {r x : V} {ω : Config (Sym2 V)}

/-- The cut uses the first step outside `S`. The remainder may re-enter `S`. -/
theorem first_exit (w : G.Walk r x) (hr : r ∈ S) (hx : x ∉ S) :
    ∃ a b, a ∈ S ∧ b ∉ S ∧ ∃ (u : G.Walk r a) (h : G.Adj a b) (v : G.Walk b x),
      (∀ t ∈ u.support, t ∈ S) ∧ u.append (.cons h v) = w := by
  induction w with
  | nil => exact (hx hr).elim
  | @cons i j k h w ih =>
    by_cases hj : j ∈ S
    · obtain ⟨a,b,ha,hb,u,hab,v,hu,he⟩ := ih hj hx
      refine ⟨a,b,ha,hb,.cons h u,hab,v,?_,?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hr
        · exact hu t ht
      · rw [Walk.cons_append, he]
    · exact ⟨i,j,hr,hj,.nil,h,w,by simpa using hr,rfl⟩

/-- All bonds of the finite certificate are open internal edges, and their
opening forces the ambient-bit box event under any change of the other bits. -/
def BoxWitness (G : SimpleGraph V) (S : Set V) (r a : V) (ω : Config (Sym2 V))
    (A : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ A, e ∈ G.edgeSet ∧ ω e = true ∧ ∀ z ∈ e, z ∈ S) ∧
  ∀ η : Config (Sym2 V), (∀ e ∈ A, η e = true) → η ∈ boxEvent G S r a

theorem box_witness [DecidableEq V] (w : (openGraph G ω).Walk r x)
    (hw : ∀ t ∈ w.support, t ∈ S) : BoxWitness G S r x ω w.edges.toFinset := by
  constructor
  · intro e he
    have h := (walk_witness w).1 e he
    exact ⟨h.1,h.2,fun t ht => hw t (Walk.mem_support_of_mem_edges (List.mem_toFinset.mp he) ht)⟩
  · intro η hη
    have he : ∀ e ∈ w.edges, e ∈ (openGraph G η).edgeSet := by
      rintro ⟨a,b⟩ he
      exact ⟨(w.adj_of_mem_edges he).1, hη _ (List.mem_toFinset.mpr he)⟩
    have hst : ∀ t ∈ (w.transfer (openGraph G η) he).support, t ∈ S := by
      rw [Walk.support_transfer]
      exact hw
    exact ⟨hw _ w.start_mem_support, hw _ w.end_mem_support,
      ⟨(w.transfer (openGraph G η) he).induce S hst⟩⟩

/-- The middle witness is the singleton unordered bond, even though the
exit is indexed by an ordered pair. Either outer witness can be empty. -/
theorem exit_witnesses (hr : r ∈ S) (hx : x ∉ S) (hw : ω ∈ event G r x) :
    ∃ a b, a ∈ S ∧ b ∉ S ∧ G.Adj a b ∧ ω s(a,b) = true ∧
      ∃ A B : Finset (Sym2 V), BoxWitness G S r a ω A ∧ Witness G b x ω B ∧
        Disjoint A {s(a,b)} ∧ Disjoint A B ∧ Disjoint ({s(a,b)} : Finset _) B := by
  obtain ⟨w,hw'⟩ := Reachable.exists_isPath hw
  obtain ⟨a,b,ha,hb,u,hab,v,hu,he⟩ := first_exit w hr hx
  have ht := hw'.isTrail
  rw [← he, Walk.isTrail_append, Walk.isTrail_cons, Walk.edges_cons] at ht
  refine ⟨a,b,ha,hb,hab.1,hab.2,_,_,box_witness u hu,walk_witness v,?_,?_,?_⟩
  · exact Finset.disjoint_singleton_right.mpr fun h =>
      ht.2.2 (List.mem_toFinset.mp h) (List.mem_cons_self ..)
  · exact List.disjoint_toFinset_iff_disjoint.mpr fun _ h1 h2 =>
      ht.2.2 h1 (List.mem_cons_of_mem _ h2)
  · exact Finset.disjoint_singleton_left.mpr fun h => ht.2.1.2 (List.mem_toFinset.mp h)

end Paths

section AllDensities
universe u
variable {E : Type u}

/-- Duplicate every bit and declare a coordinate open if either copy is open. -/
private def liftEvent (A : Set E → Prop) (U : Set (E × Bool)) : Prop := A (Prod.fst '' U)

private def copies (s : Finset E) := s ×ˢ (Finset.univ : Finset Bool)

private theorem lift_insert (e : E) (b : Bool) (A : Set E → Prop) :
    sectionOne (e,b) (liftEvent A) = liftEvent (sectionOne e A) := by
  funext U
  simp only [sectionOne,liftEvent,Set.image_insert_eq]

private theorem lift_prob (q : ℝ) (s : Finset E) (A : Set E → Prop) :
    probOn q (copies s) (liftEvent A) = probOn (1-(1-q)^2) s A := by
  induction s using Finset.induction_on generalizing A with
  | empty => simp [copies, probOn_empty, liftEvent]
  | @insert e s he ih =>
    have heq : copies (insert e s) = insert (e,false) (insert (e,true) (copies s)) := by
      ext ⟨x,b⟩
      cases b <;> simp [copies]
    have hf : (e,false) ∉ insert (e,true) (copies s) := by simp [copies, he]
    have ht : (e,true) ∉ copies s := by simp [copies, he]
    have hs : sectionOne e (sectionOne e A) = sectionOne e A := by
      funext U
      simp [sectionOne]
    rw [heq, probOn_insert q hf, lift_insert, probOn_insert q ht, probOn_insert q ht,
      lift_insert, lift_insert, hs, ih, ih, probOn_insert _ he]
    ring

private theorem lift_inc {A : Set E → Prop} (ha : Increasing A) : Increasing (liftEvent A) :=
  fun _ _ h => ha (Set.image_mono h)

private theorem lift_disjoint (A B : Set E → Prop) (U : Set (E × Bool)) :
    liftEvent (DisjointOccur A B) U → DisjointOccur (liftEvent A) (liftEvent B) U := by
  rintro ⟨s,t,hs,ht,hd,ha,hb⟩
  have he (s : Set E) (h : s ⊆ Prod.fst '' U) : Prod.fst '' (U ∩ Prod.fst ⁻¹' s) = s := by
    ext x
    constructor
    · rintro ⟨y,⟨_,hy⟩,rfl⟩
      exact hy
    · intro hx
      obtain ⟨y,hy,rfl⟩ := h hx
      exact ⟨y,⟨hy,hx⟩,rfl⟩
  refine ⟨U ∩ Prod.fst ⁻¹' s,U ∩ Prod.fst ⁻¹' t, Set.inter_subset_left,
    Set.inter_subset_left,Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp hd hx.2 hy.2),
    ?_,?_⟩
  · rwa [liftEvent, he s hs]
  · rwa [liftEvent, he t ht]

private theorem one_prob (s : Finset E) (A : Set E → Prop) :
    probOn 1 s A = if A s then 1 else 0 := by
  induction s using Finset.induction_on generalizing A with
  | empty => simp [probOn_empty]
  | @insert e s he ih =>
    by_cases h : A (insert e (s : Set E)) <;> simp [probOn_insert 1 he, ih, sectionOne, h]

/-- Induct on a lower bound for the closed probability. Each doubling step
squares that probability. The induction hypothesis applies to a new label type. -/
private theorem finite_bk_level (n : ℕ) : ∀ {F : Type u} {p : ℝ}, 0 ≤ p →
    (1/2 : ℝ)^(n+1) ≤ 1-p → ∀ (s : Finset F) {A B : Set F → Prop},
    Increasing A → Increasing B →
    probOn p s (DisjointOccur A B) ≤ probOn p s A * probOn p s B := by
  induction n with
  | zero =>
    intro F p hp h s A B ha hb
    exact probOn_bk hp (by norm_num at h; linarith) s ha hb
  | succ n ih =>
    intro F p hp h s A B ha hb
    have h0 : 0 ≤ 1-p := le_trans (by positivity) h
    let q := 1 - Real.sqrt (1-p)
    have hs : (1-q)^2 = 1-p := by
      unfold q
      rw [sub_sub_cancel, Real.sq_sqrt h0]
    have hq1 : q ≤ 1 := sub_le_self _ (Real.sqrt_nonneg _)
    have hq : 0 ≤ q := by nlinarith
    have hlevel : (1/2 : ℝ)^(n+1) ≤ 1-q := by
      have ht : ((1/2 : ℝ)^(n+1))^2 ≤ (1/2 : ℝ)^(n+1+1) := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      nlinarith [ht.trans h]
    have hbk := (probOn_mono hq hq1 (copies s) (lift_disjoint A B)).trans
      (ih hq hlevel (copies s) (lift_inc ha) (lift_inc hb))
    simpa only [lift_prob, hs, sub_sub_cancel] using hbk

/-- Finite BK on every active set, including the deterministic endpoint. -/
theorem probOn_bk_all (p : unitInterval) (s : Finset E) {A B : Set E → Prop}
    (ha : Increasing A) (hb : Increasing B) :
    probOn p s (DisjointOccur A B) ≤ probOn p s A * probOn p s B := by
  rcases p.property.2.eq_or_lt with hp | hp
  · rw [hp, one_prob, one_prob, one_prob]
    by_cases h : DisjointOccur A B s
    · rw [ite_eq_left h]
      obtain ⟨u,v,hu,hv,_,h1,h2⟩ := h
      rw [ite_eq_left (ha hu h1), ite_eq_left (hb hv h2), one_mul]
    · rw [ite_eq_right h]
      split <;> split <;> norm_num
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hp) (by norm_num : (1/2 : ℝ) < 1)
  exact finite_bk_level n p.property.1 ((pow_le_pow_of_le_one (by norm_num)
    (by norm_num) (Nat.le_succ n)).trans hn.le) s ha hb

/-- Increasing events on countably many coordinates, with finite open witnesses. -/
theorem bk_all [Countable E] {A B : Set E → Prop} (p : unitInterval)
    (ha : Increasing A) (hb : Increasing B) :
    (law E p).real (certified (DisjointOccur A B)) ≤
      (law E p).real (certified A) * (law E p).real (certified B) := by
  refine certified_bound (increasing_disjointOccur _ _) p _ fun s => ?_
  exact (probOn_bk_all p s ha hb).trans (mul_le_mul (finite_le p s A)
    (finite_le p s B) (probOn_nonneg p.property.1 p.property.2 s B) measureReal_nonneg)

theorem bk_three_all [Countable E] {A B C : Set E → Prop} (p : unitInterval)
    (ha : Increasing A) (hb : Increasing B) (hc : Increasing C) :
    (law E p).real (certified (DisjointOccurThree A B C)) ≤
      (law E p).real (certified A) * (law E p).real (certified B) * (law E p).real (certified C) := by
  rw [disjointOccurThree_eq]
  exact (bk_all p (increasing_disjointOccur _ _) hc).trans
    (mul_le_mul_of_nonneg_right (bk_all p ha hb) measureReal_nonneg)

end AllDensities

section Probability
variable {V : Type*} {G : SimpleGraph V} {S : Set V} {r a b x : V}

/-- Test a box path on ambient open labels so that all three events are
on the same product space. -/
def boxLink (G : SimpleGraph V) (S : Set V) (r a : V) (U : Set (Sym2 V)) : Prop :=
  flags U ∈ boxEvent G S r a

private theorem box_mono_bits {ω η : Config (Sym2 V)}
    (h : ∀ e, ω e = true → η e = true) (hw : ω ∈ boxEvent G S r a) :
    η ∈ boxEvent G S r a := by
  obtain ⟨hr,ha,ht⟩ := hw
  refine ⟨hr,ha,Reachable.mono ?_ ht⟩
  intro i j hij
  exact ⟨hij.1, h _ hij.2⟩

theorem increasing_boxLink (G : SimpleGraph V) (S : Set V) (r a : V) :
    Increasing (boxLink G S r a) := by
  intro U W h hw
  exact box_mono_bits (fun _ he => flags_true.mpr (h (flags_true.mp he))) hw

theorem certified_boxLink_subset (G : SimpleGraph V) (S : Set V) (r a : V) :
    certified (boxLink G S r a) ⊆ boxEvent G S r a := by
  rintro ω ⟨A,hA,hw⟩
  exact box_mono_bits (fun e he => hA e (flags_true.mp he)) hw

def bond {E : Type*} (e : E) (U : Set E) : Prop := e ∈ U

theorem bond_prob {E : Type*} (e : E) (p : unitInterval) :
    (law E p).real (certified (bond e)) = (p : ℝ) := by
  have he : certified (bond e) = (fun ω : Config E => ω e) ⁻¹' {true} := by
    ext ω
    constructor
    · rintro ⟨A,hA,h⟩
      exact hA e h
    · intro h
      exact ⟨{e},fun i hi => (Finset.mem_singleton.mp hi).symm ▸ (show ω e = true from h),
        Finset.mem_singleton_self e⟩
  rw [he]
  have hm := measurePreserving_eval_infinitePi
    (fun _ : E => bernoulliMeasure true false p) e
  exact (hm.measureReal_preimage (measurableSet_singleton true).nullMeasurableSet).trans
    (bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
      (Set.mem_singleton true) (by simp))

/-- The event charged to a directed boundary edge. -/
def exitEvent (G : SimpleGraph V) (S : Set V) (r x a b : V) : Set (Config (Sym2 V)) :=
  certified (DisjointOccurThree (boxLink G S r a) (bond s(a,b)) (link G b x))

theorem exit_cover (hr : r ∈ S) (hx : x ∉ S) {ω : Config (Sym2 V)} (h : ω ∈ event G r x) :
    ∃ a b, a ∈ S ∧ b ∉ S ∧ G.Adj a b ∧ ω ∈ exitEvent G S r x a b := by
  obtain ⟨a,b,ha,hb,hab,hop,A,B,hA,hB,h1,h2,h3⟩ := exit_witnesses hr hx h
  let C : Finset (Sym2 V) := {s(a,b)}
  refine ⟨a,b,ha,hb,hab,A ∪ C ∪ B, ?_,A,C,B,?_,?_,?_,
    Finset.disjoint_coe.mpr h1,Finset.disjoint_coe.mpr h2,Finset.disjoint_coe.mpr h3,
    hA.2 _ (fun _ he => flags_true.mpr he),Finset.mem_singleton_self _,link_of_witness hB⟩
  · intro e he
    simp only [Finset.mem_union,C,Finset.mem_singleton] at he
    rcases he with (he|rfl)|he
    · exact (hA.1 e he).2.1
    · exact hop
    · exact (hB.1 e he).2
  · exact Finset.coe_subset.mpr (Finset.subset_union_left.trans Finset.subset_union_left)
  · exact Finset.coe_subset.mpr (Finset.subset_union_right.trans Finset.subset_union_left)
  · exact Finset.coe_subset.mpr Finset.subset_union_right

theorem exit_prob [Countable V] (G : SimpleGraph V) (p : unitInterval) (S : Set V)
    (r x a b : V) : (law (Sym2 V) p).real (exitEvent G S r x a b) ≤
      (law (Sym2 V) p).real (boxEvent G S r a) * (p : ℝ) * fullTau G p b x := by
  have h := bk_three_all p (increasing_boxLink G S r a)
    (show Increasing (bond s(a,b)) from fun _ _ ht he => ht he) (increasing_link G b x)
  rw [bond_prob, certified_link] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (measureReal_mono (certified_boxLink_subset G S r a)) p.property.1) measureReal_nonneg)

/-- A finite list of directed edges covering all exits suffices. -/
theorem exit_bound [Countable V] (G : SimpleGraph V) (p : unitInterval)
    (hr : r ∈ S) (hx : x ∉ S) (D : Finset (V × V))
    (hD : ∀ a b, a ∈ S → b ∉ S → G.Adj a b → (a,b) ∈ D) :
    fullTau G p r x ≤ ∑ ab ∈ D,
      (law (Sym2 V) p).real (boxEvent G S r ab.1) * (p : ℝ) * fullTau G p ab.2 x := by
  let F := fun ab : V × V => exitEvent G S r x ab.1 ab.2
  have h : event G r x ⊆ ⋃ ab ∈ D, F ab := by
    intro ω hω
    obtain ⟨a,b,ha,hb,hab,he⟩ := exit_cover hr hx hω
    exact Set.mem_iUnion.mpr ⟨(a,b),Set.mem_iUnion.mpr ⟨hD a b ha hb hab,he⟩⟩
  exact (measureReal_mono h (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le D F).trans
    (Finset.sum_le_sum fun _ _ => exit_prob _ _ _ _ _ _ _))

end Probability

section Lattice
variable {d : ℕ}

/-- Directed nearest-neighbour edges from `S` to its complement. -/
def boundary (S : Finset (Site d)) : Finset (Site d × Site d) :=
  (S ×ˢ directions d).filter (fun ae => ae.1 + ae.2 ∉ S) |>.image
    (fun ae => (ae.1,ae.1 + ae.2))

theorem mem_boundary {S : Finset (Site d)} {a b : Site d} :
    (a,b) ∈ boundary S ↔ a ∈ S ∧ b ∉ S ∧ (lattice d).Adj a b := by
  rw [boundary, Finset.mem_image]
  constructor
  · rintro ⟨⟨u,e⟩,h,heq⟩
    change (u,u+e) = (a,b) at heq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    obtain ⟨he,ho⟩ := Finset.mem_filter.mp h
    obtain ⟨hu,hd⟩ := Finset.mem_product.mp he
    exact ⟨hu,ho,by simpa only [lattice_adj,add_sub_cancel_left] using hd⟩
  · rintro ⟨ha,hb,hab⟩
    refine ⟨(a,b-a),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hab⟩,?_⟩,?_⟩
    · simpa only [add_sub_cancel] using hb
    · simp

/-- Per-configuration specialization with a finite, oriented boundary index. -/
theorem lattice_witnesses {S : Finset (Site d)} {x : Site d} {ω : Config (Sym2 (Site d))}
    (h0 : 0 ∈ S) (hx : x ∉ S) (hw : ω ∈ event (lattice d) 0 x) :
    ∃ a b, (a,b) ∈ boundary S ∧ ω s(a,b) = true ∧
      ∃ A B : Finset (Sym2 (Site d)), BoxWitness (lattice d) S 0 a ω A ∧
        Witness (lattice d) b x ω B ∧ Disjoint A {s(a,b)} ∧ Disjoint A B ∧
        Disjoint ({s(a,b)} : Finset _) B := by
  obtain ⟨a,b,ha,hb,hab,ho,hw'⟩ := exit_witnesses (S := (S : Set (Site d))) h0 hx hw
  exact ⟨a,b,mem_boundary.mpr ⟨ha,hb,hab⟩,ho,hw'⟩

/-- First-exit bound for any finite set on the integer lattice at every density. -/
theorem lattice_exit_bound (p : unitInterval) {S : Finset (Site d)} {x : Site d}
    (h0 : 0 ∈ S) (hx : x ∉ S) :
    fullTau (lattice d) p 0 x ≤ ∑ ab ∈ boundary S,
      (law (Sym2 (Site d)) p).real (boxEvent (lattice d) S 0 ab.1) * (p : ℝ) *
        fullTau (lattice d) p ab.2 x :=
  exit_bound (lattice d) p (S := (S : Set (Site d))) h0 hx (boundary S)
    (fun _ _ ha hb hab => mem_boundary.mpr ⟨ha,hb,hab⟩)

end Lattice
end PercolationIR.ExitPath
