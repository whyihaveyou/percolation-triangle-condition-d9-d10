import PercolationIR.Endpoint

/-! Analytic interface for the exploration identity and the loss bound. -/
noncomputable section
open Filter Set Topology
namespace PercolationIR

/-- `loss` is the unnormalized mass lost when the explored cluster is removed.
`U` denotes the shifted triangle diagram. Both identifications remain model inputs. -/
def RussoInput (χ : ℝ → ℝ) (n u p : ℝ) : Prop :=
  0 < χ p ∧ ∃ d U loss : ℝ, HasDerivAt χ d p ∧ U ≤ u ∧
    0 ≤ loss ∧ loss ≤ n * χ p ^ 2 * U ∧ (1-p) * d = n * χ p ^ 2 - loss

theorem rates_of_russo {χ : ℝ → ℝ} {s p P n u : ℝ} (hn : 0 < n) (hu : u < 1)
    (hp : p ∈ Icc s P) (hP : P < 1) (h : RussoInput χ n u p) :
    Rates χ (n * (1-u) / (1-s)) (n / (1-P)) p := by
  obtain ⟨hc,d,U,loss,hd,hU,h0,hl,he⟩ := h
  have pos : 0 < χ p ^ 2 := pow_pos hc _
  have hp1 := sub_pos.mpr (hp.2.trans_lt hP)
  have hs1 := sub_pos.mpr (hp.1.trans_lt (hp.2.trans_lt hP))
  have hm := hl.trans (mul_le_mul_of_nonneg_left hU (mul_pos hn pos).le)
  have hlow : n * (1-u) * χ p ^ 2 ≤ (1-p) * d := by linarith only [hm,he]
  have hd0 : 0 < d := pos_of_mul_pos_right
    (lt_of_lt_of_le (mul_pos (mul_pos hn (sub_pos.mpr hu)) pos) hlow) hp1.le
  have hinv := hd.inv hc.ne'
  refine ⟨hc,by rw [hinv.deriv]; exact hinv,?_⟩
  rw [hinv.deriv, neg_div, neg_neg]
  constructor
  · apply (div_le_div_iff₀ hs1 pos).mpr
    rw [mul_comm d]
    exact hlow.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hp.1 1) hd0.le)
  · apply (div_le_div_iff₀ pos (sub_pos.mpr hP)).mpr
    have h1 := mul_le_mul_of_nonneg_right (sub_le_sub_left hp.2 1) hd0.le
    linarith only [h1,he,h0]

/-- The seed, continuity, local strict improvement and local diagram controls
are the open inputs supplied by the two candidate arguments. -/
structure WindowInput (χ E : ℝ → ℝ) (pc s P n u : ℝ) : Prop where
  subcritical : s < pc
  diverges : Tendsto χ (𝓝[<] pc) atTop
  start : E s ≤ 0
  continuous : ∀ q ∈ Icc s P, q < pc → ContinuousOn E (Icc s q)
  improve : ∀ p ∈ Icc s P, p < pc → E p ≤ 0 → E p < 0
  russo : ∀ p ∈ Icc s P, p < pc → E p ≤ 0 → RussoInput χ n u p

/-- All conclusions retain the original subcritical range `s ≤ p < pc`. -/
def Result (χ : ℝ → ℝ) (pc s P n u cap : ℝ) : Prop :=
  pc < cap ∧ pc < P ∧ (∀ p ∈ Ico s pc,
    1 / (n / (1-P) * (pc-p)) ≤ χ p ∧ χ p ≤ 1 / (n * (1-u) / (1-s) * (pc-p))) ∧
    GammaOne χ pc

theorem window {χ E : ℝ → ℝ} {pc s P n u r cap : ℝ} (h : WindowInput χ E pc s P n u)
    (hn : 0 < n) (hu : u < 1) (hsP : s < P) (hP : P < 1) (hcap : cap ≤ P)
    (hseed : (χ s)⁻¹ ≤ r) (hmargin : r < n * (1-u) / (1-s) * (cap-s)) :
    Result χ pc s P n u cap := by
  have ha := div_pos (mul_pos hn (sub_pos.mpr hu)) (sub_pos.mpr (hsP.trans hP))
  have hb := div_pos hn (sub_pos.mpr hP)
  have step : ∀ p ∈ Icc s P, p < pc → Rates χ (n * (1-u) / (1-s)) (n / (1-P)) p := by
    intro p hp hpc
    have good := propagate hp.1 (h.continuous p hp hpc) h.start
      (fun x hx => h.improve x ⟨hx.1,hx.2.trans hp.2⟩ (hx.2.trans_lt hpc))
    exact rates_of_russo hn hu hp hP (h.russo p hp hpc good.le)
  have hs := hseed.trans_lt hmargin
  obtain ⟨est,hpc,chi,lim⟩ := endpoint h.subcritical hsP ha hb
    (hs.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right hcap s) ha.le)) h.diverges step
  have aux : (χ s)⁻¹ / (n * (1-u) / (1-s)) < cap-s := (div_lt_iff₀ ha).mpr (by rwa [mul_comm])
  exact ⟨by linarith only [est,aux],hpc,chi,lim⟩

/-- The two seeds in the separate manuscripts suffice. -/
theorem nine_of_seed {χ E : ℝ → ℝ} {pc : ℝ}
    (h : WindowInput χ E pc (1/17) (3/50) 18 0.36520) (seed : 70.90959 ≤ χ (1/17)) :
    Result χ pc (1/17) (3/50) 18 0.36520 0.0599852 := by
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 70.90959) seed
  rw [one_div] at hi
  exact window h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hi (by norm_num)

theorem ten_of_seed {χ E : ℝ → ℝ} {pc : ℝ}
    (h : WindowInput χ E pc (1/19) 0.053978375397 20 0.285) (seed : 55 ≤ χ (1/19)) :
    Result χ pc (1/19) 0.053978375397 20 0.285 0.053837 := by
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 55) seed
  rw [one_div] at hi
  exact window h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hi (by norm_num)

end PercolationIR
