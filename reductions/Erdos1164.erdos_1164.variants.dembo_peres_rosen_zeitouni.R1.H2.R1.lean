import OMAReductions.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R1

-- Reduction Erdos1164.erdos_1164.variants.dembo_peres_rosen_zeitouni.R1.H2.R1 of step Erdos1164.erdos_1164.variants.dembo_peres_rosen_zeitouni.R1.H2
-- Credit: @ADB991
--
-- The upper bound limsup P(D_n covered by time e^{q (log n)^2}) <= e^{-4/q} is split into a
-- statement about the cover of D_n measured in visits to the origin and a statement about the
-- number of visits to the origin by a fixed time. Write L_m = localTime coord m s (0,0), the
-- number of times k <= m with s_k = 0.
--
-- H1 (Dembo, Peres, Rosen and Zeitouni, Ann. of Math. 160 (2004), arXiv math/0107191, Section 5,
-- Lemma 5.1): for every c < 4/pi, the probability that D_n is covered at some time m with
-- L_m <= c (log n)^2 tends to 0. Lemma 5.1 states liminf N_n / phi_n >= 2/3 in probability, where
-- N_n is the number of excursions from the boundary of D_{2n} to the boundary of D_{n (log n)^3}
-- needed to cover D_n and phi_n = (log n)^2 / log log n. Each such excursion visits 0 on average
-- (2/pi) log((log n)^3) (1 + o(1)) times, with relative fluctuations o(1), so (2/3) phi_n excursions
-- carry (4/pi) (log n)^2 visits to 0. Together with H1 of the companion reduction R1.H1.R1 this says
-- that the number of visits to 0 needed to cover D_n, divided by (log n)^2, tends to 4/pi in
-- probability.
--
-- H2 (Erdos and Taylor, Acta Math. Acad. Sci. Hungar. 11 (1960)): L_n / log n converges in law to
-- an exponential variable of mean 1/pi, so P(L_{floor(e^x)} >= a x) -> e^{-pi a}. Only the limsup
-- half is needed here.
--
-- main: with T = floor(e^{q (log n)^2}) and c slightly below 4/pi, if D_n is covered by T then
-- either L_T > c (log n)^2 or D_n is covered at the time m = T with L_m <= c (log n)^2. Hence
-- P(covered by T) <= P(L_T >= c (log n)^2) + P(covered within c (log n)^2 visits), bounded by H2
-- (at x = q (log n)^2, a = c/q) and H1.

namespace OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R1_H2_R1

open MeasureTheory Filter Erdos1165 Erdos1164
open scoped ProbabilityTheory Topology ENNReal

/-- H1: for every `c < 4/π`, the probability that the disc `D_n` is covered before the walk has
made more than `c (log n)^2` visits to the origin tends to `0` (DPRZ04). -/
def H1 : Prop :=
  ∀ c : ℝ, c < 4 / Real.pi → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count Erdos1165.steps)
      {s : ℕ → ℤ × ℤ | ∃ m : ℕ,
        (Erdos1165.localTime (fun k (s : ℕ → ℤ × ℤ) => s k) m s (0, 0) : ℝ) ≤
            c * Real.log n ^ 2 ∧
          Erdos1164.Covers (fun k (s : ℕ → ℤ × ℤ) => s k) m s (Erdos1164.openDisc n)}).toReal ≤ ε

/-- H2: the upper half of the Erdős–Taylor theorem, `limsup P(L_{⌊e^x⌋} ≥ a x) ≤ e^{-π a}`. -/
def H2 : Prop :=
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count Erdos1165.steps)
      {s : ℕ → ℤ × ℤ | a * x ≤
        (Erdos1165.localTime (fun k (s : ℕ → ℤ × ℤ) => s k) ⌊Real.exp x⌋₊ s (0, 0) : ℝ)}).toReal ≤
      Real.exp (-Real.pi * a) + ε

/-- `e^{-π (4/π - δ)/t} ≤ e^{-4/t} + (e^{π δ / t} - 1)` for `δ ≥ 0`, `t > 0`. -/
lemma exp_shift_le {t δ : ℝ} (ht : 0 < t) (hδ : 0 ≤ δ) :
    Real.exp (-Real.pi * ((4 / Real.pi - δ) / t)) ≤
      Real.exp (-4 / t) + (Real.exp (Real.pi * δ / t) - 1) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have e1 : -Real.pi * ((4 / Real.pi - δ) / t) = -4 / t + Real.pi * δ / t := by
    field_simp
    ring
  rw [e1, Real.exp_add]
  have h2 : Real.exp (-4 / t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) ht.le
  have h3 : 1 ≤ Real.exp (Real.pi * δ / t) := Real.one_le_exp (by positivity)
  have h4 : 0 < Real.exp (-4 / t) := Real.exp_pos _
  nlinarith

/-- One step is uniform on the four unit vectors: a probability measure. -/
lemma isProbabilityMeasure_step :
    IsProbabilityMeasure (ProbabilityTheory.cond Measure.count Erdos1165.steps) := by
  have hfin : Erdos1165.steps.Finite := by simp [Erdos1165.steps]
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · exact (Measure.count_ne_zero_iff).mpr ⟨(1, 0), by simp [Erdos1165.steps]⟩
  · exact (Measure.count_apply_lt_top.mpr hfin).ne

theorem main : H1 → H2 → OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R1.H2 := by
  intro h1 h2 q hq ε hε
  haveI := isProbabilityMeasure_step
  haveI hP : IsProbabilityMeasure (Measure.infinitePi
      (fun _ : ℕ => ProbabilityTheory.cond Measure.count Erdos1165.steps)) := inferInstance
  set μ := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count Erdos1165.steps)
  set coord : ℕ → (ℕ → ℤ × ℤ) → ℤ × ℤ := fun k s => s k
  set t : ℝ := (q : ℝ)
  have ht : 0 < t := Rat.cast_pos.mpr hq
  have hpi : 0 < Real.pi := Real.pi_pos
  -- the constants: 0 < c < 4/π with e^{-π c/t} ≤ e^{-4/t} + ε/2
  set y : ℝ := min (min 1 (ε / 4)) (2 / t)
  have hy0 : 0 < y := by simp only [y]; positivity
  have hy1 : y ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hyε : y ≤ ε / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hyt : y ≤ 2 / t := min_le_right _ _
  set δ : ℝ := y * t / Real.pi
  have hδ : 0 < δ := by positivity
  set c : ℝ := 4 / Real.pi - δ
  have hc : c < 4 / Real.pi := by simp only [c]; linarith
  have hc0 : 0 < c := by
    have : δ ≤ 2 / Real.pi := by
      simp only [δ]
      rw [div_le_div_iff_of_pos_right hpi]
      calc y * t ≤ 2 / t * t := mul_le_mul_of_nonneg_right hyt ht.le
        _ = 2 := by field_simp
    have : 2 / Real.pi < 4 / Real.pi := div_lt_div_of_pos_right (by norm_num) hpi
    simp only [c]; linarith
  set a : ℝ := c / t
  have ha : 0 < a := by positivity
  have hexp : Real.exp (-Real.pi * a) ≤ Real.exp (-4 / t) + ε / 2 := by
    have h := exp_shift_le ht hδ.le
    have e : Real.pi * δ / t = y := by
      simp only [δ]; field_simp
    rw [e] at h
    have hb : |Real.exp y - 1| ≤ 2 * |y| := Real.abs_exp_sub_one_le (by rw [abs_of_pos hy0]; exact hy1)
    rw [abs_of_pos hy0] at hb
    have hb' : Real.exp y - 1 ≤ 2 * y := (le_abs_self _).trans hb
    have : Real.exp (-Real.pi * a) = Real.exp (-Real.pi * ((4 / Real.pi - δ) / t)) := rfl
    rw [this]
    linarith
  -- the time scale x_n = t (log n)^2 tends to infinity
  have hx : Tendsto (fun n : ℕ => t * Real.log n ^ 2) atTop atTop := by
    have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hl2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp hl
    exact hl2.const_mul_atTop ht
  have hE := hx.eventually (h2 a ha (ε / 4) (by positivity))
  have hB := h1 c hc (ε / 4) (by positivity)
  filter_upwards [hE, hB] with n hEn hBn
  set T : ℕ := ⌊Real.exp (t * Real.log n ^ 2)⌋₊
  set A := {s : ℕ → ℤ × ℤ | Covers coord T s (openDisc n)}
  set E := {s : ℕ → ℤ × ℤ | a * (t * Real.log n ^ 2) ≤ (localTime coord T s (0, 0) : ℝ)}
  set B := {s : ℕ → ℤ × ℤ | ∃ m : ℕ, (localTime coord m s (0, 0) : ℝ) ≤ c * Real.log n ^ 2 ∧
    Covers coord m s (openDisc n)}
  have hsub : A ⊆ E ∪ B := by
    intro s hs
    have e : a * (t * Real.log n ^ 2) = c * Real.log n ^ 2 := by
      simp only [a]; field_simp
    by_cases he : c * Real.log n ^ 2 ≤ (localTime coord T s (0, 0) : ℝ)
    · left
      show a * (t * Real.log n ^ 2) ≤ (localTime coord T s (0, 0) : ℝ)
      rw [e]; exact he
    · right
      exact ⟨T, (not_le.mp he).le, hs⟩
  have hmeas : μ.real A ≤ μ.real E + μ.real B :=
    (measureReal_mono hsub).trans (measureReal_union_le E B)
  have hEn' : μ.real E ≤ Real.exp (-Real.pi * a) + ε / 4 := hEn
  have hBn' : μ.real B ≤ ε / 4 := hBn
  show μ.real A ≤ Real.exp (-4 / t) + ε
  linarith

end OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R1_H2_R1
