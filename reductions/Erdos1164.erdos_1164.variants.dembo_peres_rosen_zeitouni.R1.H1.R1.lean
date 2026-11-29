import OMAReductions.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R1

-- Reduction Erdos1164.erdos_1164.variants.dembo_peres_rosen_zeitouni.R1.H1.R1 of step Erdos1164.erdos_1164.variants.dembo_peres_rosen_zeitouni.R1.H1
-- Credit: @ADB991
--
-- The lower bound liminf P(D_n covered by time e^{q (log n)^2}) >= e^{-4/q} is split into a
-- statement about the cover of D_n measured in visits to the origin and a statement about the
-- number of visits to the origin by a fixed time. Write L_m = localTime coord m s (0,0), the
-- number of times k <= m with s_k = 0.
--
-- H1 (Dembo, Peres, Rosen and Zeitouni, Ann. of Math. 160 (2004), arXiv math/0107191, Section 5):
-- for every c > 4/pi, with probability tending to 1 the disc D_n is covered at a time m with
-- L_m <= c (log n)^2. Source: let N_n be the number of excursions from the boundary of D_{2n} to the
-- boundary of D_{n (log n)^3} needed to cover D_n and phi_n = (log n)^2 / log log n. Lemma 5.1 of
-- DPRZ gives liminf N_n / phi_n >= 2/3 in probability, and the Remark after it states that the same
-- proof gives N_n / phi_n -> 2/3; this hypothesis is the upper half of that limit (not written out
-- in DPRZ). Each such excursion visits 0 on average (2/pi) log((log n)^3) (1 + o(1)) times, with
-- relative fluctuations o(1), so (2/3) phi_n excursions carry (4/pi) (log n)^2 visits to 0.
-- Compare also the torus cover time (4/pi) (n log n)^2 with mean return time n^2.
--
-- H2 (Erdos and Taylor, Acta Math. Acad. Sci. Hungar. 11 (1960); Revesz, Random Walk in Random and
-- Non-Random Environments, Theorem on local time at the origin): L_n / log n converges in law to an
-- exponential variable of mean 1/pi, so P(L_{floor(e^x)} >= a x) -> e^{-pi a}. Only the liminf
-- half is needed here.
--
-- main: take c' slightly above c > 4/pi. With T = floor(e^{q (log n)^2}), on the event
-- L_T >= c' (log n)^2 any time m with L_m <= c (log n)^2 satisfies m < T, so covering at m gives
-- covering at T. Hence P(covered by T) >= P(L_T >= c' (log n)^2) - P(bad), and both terms are
-- controlled by H2 (at x = q (log n)^2, a = c'/q) and H1.

namespace OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R1_H1_R1

open MeasureTheory Filter Erdos1165 Erdos1164
open scoped ProbabilityTheory Topology ENNReal

/-- H1: the disc `D_n` is covered before the walk has made more than `c (log n)^2` visits to the
origin, with probability tending to `1`, for every `c > 4/π` (DPRZ04). -/
def H1 : Prop :=
  ∀ c : ℝ, 4 / Real.pi < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count Erdos1165.steps)
      {s : ℕ → ℤ × ℤ | ¬ ∃ m : ℕ,
        (Erdos1165.localTime (fun k (s : ℕ → ℤ × ℤ) => s k) m s (0, 0) : ℝ) ≤
            c * Real.log n ^ 2 ∧
          Erdos1164.Covers (fun k (s : ℕ → ℤ × ℤ) => s k) m s (Erdos1164.openDisc n)}).toReal ≤ ε

/-- H2: the lower half of the Erdős–Taylor theorem, `liminf P(L_{⌊e^x⌋} ≥ a x) ≥ e^{-π a}`. -/
def H2 : Prop :=
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    Real.exp (-Real.pi * a) - ε ≤
      (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count Erdos1165.steps)
        {s : ℕ → ℤ × ℤ | a * x ≤
          (Erdos1165.localTime (fun k (s : ℕ → ℤ × ℤ) => s k) ⌊Real.exp x⌋₊ s (0, 0) : ℝ)}).toReal

lemma localTime_mono {Ω : Type*} (X : ℕ → Ω → ℤ × ℤ) (ω : Ω) (x : ℤ × ℤ) {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) : localTime X m₁ ω x ≤ localTime X m₂ ω x :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ h)))

lemma covers_mono' {Ω : Type*} (X : ℕ → Ω → ℤ × ℤ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (ω : Ω) (S : Set (ℤ × ℤ)) (h : Covers X m₁ ω S) : Covers X m₂ ω S := by
  intro x hx
  obtain ⟨k, hk, heq⟩ := h x hx
  exact ⟨k, le_trans hk hm, heq⟩

/-- `e^{-π (4/π + δ)/t} ≥ e^{-4/t} - π δ / t` for `δ ≥ 0`, `t > 0`. -/
lemma exp_shift_ge {t δ : ℝ} (ht : 0 < t) (hδ : 0 ≤ δ) :
    Real.exp (-4 / t) - Real.pi * δ / t ≤ Real.exp (-Real.pi * ((4 / Real.pi + δ) / t)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have e1 : -Real.pi * ((4 / Real.pi + δ) / t) = -4 / t + -(Real.pi * δ / t) := by
    field_simp
    ring
  rw [e1, Real.exp_add]
  have h1 : 1 - Real.pi * δ / t ≤ Real.exp (-(Real.pi * δ / t)) := by
    linarith [Real.add_one_le_exp (-(Real.pi * δ / t))]
  have h2 : Real.exp (-4 / t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) ht.le
  have h3 : 0 ≤ Real.pi * δ / t := by positivity
  have h4 : 0 < Real.exp (-4 / t) := Real.exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left h1 h4.le]

/-- One step is uniform on the four unit vectors: a probability measure. -/
lemma isProbabilityMeasure_step :
    IsProbabilityMeasure (ProbabilityTheory.cond Measure.count Erdos1165.steps) := by
  have hfin : Erdos1165.steps.Finite := by simp [Erdos1165.steps]
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · exact (Measure.count_ne_zero_iff).mpr ⟨(1, 0), by simp [Erdos1165.steps]⟩
  · exact (Measure.count_apply_lt_top.mpr hfin).ne

theorem main : H1 → H2 → OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R1.H1 := by
  intro h1 h2 q hq ε hε
  haveI := isProbabilityMeasure_step
  haveI hP : IsProbabilityMeasure (Measure.infinitePi
      (fun _ : ℕ => ProbabilityTheory.cond Measure.count Erdos1165.steps)) := inferInstance
  set μ := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count Erdos1165.steps)
  set coord : ℕ → (ℕ → ℤ × ℤ) → ℤ × ℤ := fun k s => s k
  set t : ℝ := (q : ℝ)
  have ht : 0 < t := Rat.cast_pos.mpr hq
  have hpi : 0 < Real.pi := Real.pi_pos
  -- the constants: 4/π < c < c', with e^{-π c'/t} ≥ e^{-4/t} - ε/2
  set δ : ℝ := ε * t / (2 * Real.pi)
  have hδ : 0 < δ := by positivity
  set c : ℝ := 4 / Real.pi + δ / 2
  set c' : ℝ := 4 / Real.pi + δ
  have hc : 4 / Real.pi < c := by simp only [c]; linarith
  have hcc' : c < c' := by simp only [c, c']; linarith
  set a : ℝ := c' / t
  have ha : 0 < a := by
    have : 0 < c' := by simp only [c']; positivity
    positivity
  have hexp : Real.exp (-4 / t) - ε / 2 ≤ Real.exp (-Real.pi * a) := by
    have := exp_shift_ge ht hδ.le
    have e : Real.pi * δ / t = ε / 2 := by
      simp only [δ]; field_simp
    rw [e] at this
    simpa [a, c'] using this
  -- the time scale x_n = t (log n)^2 tends to infinity
  have hx : Tendsto (fun n : ℕ => t * Real.log n ^ 2) atTop atTop := by
    have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hl2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp hl
    exact hl2.const_mul_atTop ht
  have hE := hx.eventually (h2 a ha (ε / 4) (by positivity))
  have hB := h1 c hc (ε / 4) (by positivity)
  filter_upwards [hE, hB, eventually_ge_atTop 2] with n hEn hBn hn2
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hlog2 : 0 < Real.log (n : ℝ) ^ 2 := by positivity
  set T : ℕ := ⌊Real.exp (t * Real.log n ^ 2)⌋₊
  set A := {s : ℕ → ℤ × ℤ | Covers coord T s (openDisc n)}
  set E := {s : ℕ → ℤ × ℤ | a * (t * Real.log n ^ 2) ≤ (localTime coord T s (0, 0) : ℝ)}
  set B := {s : ℕ → ℤ × ℤ | ¬ ∃ m : ℕ, (localTime coord m s (0, 0) : ℝ) ≤ c * Real.log n ^ 2 ∧
    Covers coord m s (openDisc n)}
  have hsub : E ⊆ A ∪ B := by
    intro s hs
    by_cases hb : s ∈ B
    · exact Or.inr hb
    · left
      simp only [B, Set.mem_setOf_eq, not_not] at hb
      obtain ⟨m, hm, hcov⟩ := hb
      have hs' : c' * Real.log n ^ 2 ≤ (localTime coord T s (0, 0) : ℝ) := by
        have e : a * (t * Real.log n ^ 2) = c' * Real.log n ^ 2 := by
          simp only [a]; field_simp
        simpa [E, e] using hs
      have hlt : (localTime coord m s (0, 0) : ℝ) < (localTime coord T s (0, 0) : ℝ) := by
        have : c * Real.log n ^ 2 < c' * Real.log n ^ 2 := mul_lt_mul_of_pos_right hcc' hlog2
        linarith
      have hmT : m ≤ T := by
        by_contra hcon
        have := localTime_mono coord s (0, 0) (le_of_lt (not_le.mp hcon))
        have : (localTime coord T s (0, 0) : ℝ) ≤ (localTime coord m s (0, 0) : ℝ) := by
          exact_mod_cast this
        linarith
      exact covers_mono' coord hmT s _ hcov
  have hmeas : μ.real E ≤ μ.real A + μ.real B :=
    (measureReal_mono hsub).trans (measureReal_union_le A B)
  have hEn' : Real.exp (-Real.pi * a) - ε / 4 ≤ μ.real E := hEn
  have hBn' : μ.real B ≤ ε / 4 := hBn
  show Real.exp (-4 / t) - ε ≤ μ.real A
  linarith

end OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R1_H1_R1
