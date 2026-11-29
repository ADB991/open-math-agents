import OMAReductions.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R1_H2_R1

/-!
# Step Erdos1164.erdos_1164.variants.dembo_peres_rosen_zeitouni.R1.H2.R1.H2 (Erdős–Taylor, upper half)

Credit: @ADB991. The planar random-walk infrastructure in namespace `OMA.H2DPRZ` (distribution of
the walk, the Wallis bounds on `p_{2j}(0)`, the discounted Green function, and the generating
function of the time of the `m`-th visit) is reused verbatim from the merged proof
`proofs/Erdos1166.erdos_1166.variants.dembo_peres_rosen_zeitouni.R1.H2.lean`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology Real
open Erdos1165

namespace OMA.H2DPRZ

/-- Partial sums of a step sequence. -/
def pos (y : ℕ → ℤ × ℤ) (t : ℕ) : ℤ × ℤ := ∑ i ∈ Finset.range t, y i

/-- Shift of a step sequence by `t` steps. -/
def sh (t : ℕ) (y : ℕ → ℤ × ℤ) : ℕ → ℤ × ℤ := fun i ↦ y (t + i)

/-- Sample path of steps. -/
def path {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) (ω : Ω) : ℕ → ℤ × ℤ := fun i ↦ X i ω

/-- `A` depends only on the first `m` steps. -/
def Det (m : ℕ) (A : Set (ℕ → ℤ × ℤ)) : Prop :=
  ∀ y y' : ℕ → ℤ × ℤ, (∀ i < m, y i = y' i) → y ∈ A → y' ∈ A

lemma pos_zero (y : ℕ → ℤ × ℤ) : pos y 0 = 0 := by simp [pos]

lemma pos_succ (y : ℕ → ℤ × ℤ) (t : ℕ) : pos y (t + 1) = pos y t + y t :=
  Finset.sum_range_succ _ _

lemma pos_shift (y : ℕ → ℤ × ℤ) (t s : ℕ) : pos y (t + s) = pos y t + pos (sh t y) s :=
  Finset.sum_range_add _ _ _

lemma pos_congr {y y' : ℕ → ℤ × ℤ} {m t : ℕ} (h : ∀ i < m, y i = y' i) (ht : t ≤ m) :
    pos y t = pos y' t :=
  Finset.sum_congr rfl fun i hi ↦ h i (by rw [Finset.mem_range] at hi; omega)

lemma sh_zero (y : ℕ → ℤ × ℤ) : sh 0 y = y := funext fun i ↦ by simp [sh]

lemma sh_sh (a b : ℕ) (y : ℕ → ℤ × ℤ) : sh a (sh b y) = sh (b + a) y :=
  funext fun i ↦ by simp [sh, add_assoc]

def ext (m : ℕ) (z : Fin m → ℤ × ℤ) : ℕ → ℤ × ℤ := fun i ↦ if h : i < m then z ⟨i, h⟩ else 0

lemma map_window {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (n j : ℕ) :
    Measure.map (fun ω (i : Fin n) ↦ X (j + i) ω) ℙ =
      Measure.pi (fun _ : Fin n ↦ Measure.map (X 0) ℙ) := by
  have hind : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ X (j + i)) ℙ :=
    hX.indep.precomp (g := fun i : Fin n ↦ j + (i : ℕ)) fun a b h ↦ Fin.ext (by simpa using h)
  rw [(ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun i ↦ (hX.measurable _).aemeasurable).mp hind]
  congr 1
  funext i
  exact Eq.trans (hX.isUniform (j + i)) (Eq.symm (hX.isUniform 0))

lemma det_pre {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det m A)
    (j : ℕ) : {ω | sh j (path X ω) ∈ A} =
      (fun ω (i : Fin m) ↦ X (j + i) ω) ⁻¹' {z | ext m z ∈ A} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · exact hA _ _ fun i hi ↦ by simp [ext, hi, sh, path]
  · exact hA _ _ fun i hi ↦ by simp [ext, hi, sh, path]

lemma meas_window {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (m j : ℕ) :
    Measurable (fun ω (i : Fin m) ↦ X (j + i) ω) :=
  measurable_pi_iff.mpr fun _ ↦ hX.measurable _

lemma det_meas {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det m A) (j : ℕ) :
    MeasurableSet {ω | sh j (path X ω) ∈ A} := by
  rw [det_pre X hA j]
  exact meas_window hX m j (Set.to_countable _).measurableSet

lemma path_eq {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) (A : Set (ℕ → ℤ × ℤ)) :
    {ω | path X ω ∈ A} = {ω | sh 0 (path X ω) ∈ A} := by
  simp only [sh_zero]

lemma prob_shift {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)}
    (hA : Det m A) (j : ℕ) :
    ℙ {ω | sh j (path X ω) ∈ A} = ℙ {ω | path X ω ∈ A} := by
  have hT : MeasurableSet {z : Fin m → ℤ × ℤ | ext m z ∈ A} := (Set.to_countable _).measurableSet
  rw [path_eq, det_pre X hA, det_pre X hA, ← Measure.map_apply (meas_window hX m j) hT,
    ← Measure.map_apply (meas_window hX m 0) hT, map_window hX, map_window hX]

lemma preA {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {t : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det t A) :
    {ω | path X ω ∈ A} = (fun ω (i : Finset.range t) ↦ X i ω) ⁻¹'
      {z | (fun i ↦ if h : i ∈ Finset.range t then z ⟨i, h⟩ else 0) ∈ A} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · exact hA _ _ fun i hi ↦ by simp [hi, path]
  · exact hA _ _ fun i hi ↦ by simp [hi, path]

lemma preB {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {t s : ℕ} {B : Set (ℕ → ℤ × ℤ)} (hB : Det s B) :
    {ω | sh t (path X ω) ∈ B} = (fun ω (i : Finset.Ico t (t + s)) ↦ X i ω) ⁻¹'
      {z | (fun i ↦ if h : t + i ∈ Finset.Ico t (t + s) then z ⟨t + i, h⟩ else 0) ∈ B} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  have key : ∀ i < s, sh t (path X ω) i =
      (fun i ↦ if h : t + i ∈ Finset.Ico t (t + s) then
        (fun (i : Finset.Ico t (t + s)) ↦ X i ω) ⟨t + i, h⟩ else 0) i := by
    intro i hi
    have hm : t + i ∈ Finset.Ico t (t + s) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    simp [hm, sh, path]
  constructor
  · exact hB _ _ key
  · exact hB _ _ fun i hi ↦ (key i hi).symm

lemma prob_block {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {t s : ℕ}
    {A B : Set (ℕ → ℤ × ℤ)} (hA : Det t A) (hB : Det s B) :
    ℙ {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} =
      ℙ {ω | path X ω ∈ A} * ℙ {ω | path X ω ∈ B} := by
  have hdisj : Disjoint (Finset.range t) (Finset.Ico t (t + s)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_range] at ha
    rw [Finset.mem_Ico] at hb
    omega
  have hind := hX.indep.indepFun_finset (Finset.range t) (Finset.Ico t (t + s)) hdisj
    hX.measurable
  have hset : {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} =
      {ω | path X ω ∈ A} ∩ {ω | sh t (path X ω) ∈ B} := rfl
  rw [hset, ← prob_shift hX hB t, preA X hA, preB X hB]
  exact hind.measure_inter_preimage_eq_mul _ _ (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet

lemma meas_block {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) {t s : ℕ} {A B : Set (ℕ → ℤ × ℤ)}
    (hA : Det t A) (hB : Det s B) :
    MeasurableSet {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} := by
  have h1 : MeasurableSet {ω | path X ω ∈ A} := by rw [path_eq]; exact det_meas hX hA 0
  exact h1.inter (det_meas hX hB t)

/-- Number of `±1` paths of length `t` ending at `u`. -/
def c : ℕ → ℤ → ℕ
  | 0, u => if u = 0 then 1 else 0
  | t + 1, u => c t (u - 1) + c t (u + 1)

lemma c_neg : ∀ (t : ℕ) (u : ℤ), u < -(t : ℤ) → c t u = 0
  | 0, u, h => by simp [c]; omega
  | t + 1, u, h => by
    simp only [c]
    rw [c_neg t (u - 1) (by push_cast at h; omega), c_neg t (u + 1) (by push_cast at h; omega)]

lemma c_symm : ∀ (t : ℕ) (u : ℤ), c t (-u) = c t u
  | 0, u => by simp [c]
  | t + 1, u => by
    simp only [c]
    rw [show -u - 1 = -(u + 1) by ring, show -u + 1 = -(u - 1) by ring, c_symm t, c_symm t]
    ring

lemma c_far : ∀ (t : ℕ) (a : ℤ), (t : ℤ) < |a| → c t a = 0
  | 0, a, h => by simp [c, abs_pos.mp (show 0 < |a| from h)]
  | t + 1, a, h => by
    simp only [c]
    rw [c_far t (a - 1) (by
      push_cast at h
      rcases lt_abs.mp h with hp | hn <;> apply lt_abs.mpr <;> omega),
      c_far t (a + 1) (by
      push_cast at h
      rcases lt_abs.mp h with hp | hn <;> apply lt_abs.mpr <;> omega), add_zero]

lemma c_odd : ∀ (t : ℕ) (u : ℤ), ((t : ℤ) + u) % 2 = 1 → c t u = 0
  | 0, u, h => by simp [c]; omega
  | t + 1, u, h => by
    simp only [c]
    rw [c_odd t (u - 1) (by push_cast at h; omega), c_odd t (u + 1) (by push_cast at h; omega)]

lemma c_choose : ∀ (t i : ℕ), c t (2 * (i : ℤ) - t) = t.choose i
  | 0, i => by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simp [c]
    · simp [c, Nat.choose_eq_zero_of_lt h]; omega
  | t + 1, 0 => by
    simp only [c, Nat.choose_zero_right]
    rw [c_neg t _ (by push_cast; omega)]
    have := c_choose t 0
    simp only [Nat.choose_zero_right] at this
    rw [show (2 * ((0 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1) = 2 * ((0 : ℕ) : ℤ) - (t : ℤ) by
      push_cast; ring, this]
  | t + 1, i + 1 => by
    simp only [c, Nat.choose_succ_succ]
    have h1 := c_choose t i
    have h2 := c_choose t (i + 1)
    rw [show (2 * ((i + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) - 1) = 2 * (i : ℤ) - t by push_cast; ring,
      show (2 * ((i + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1) = 2 * ((i + 1 : ℕ) : ℤ) - t by
        push_cast; ring, h1, h2]

lemma c_even (j : ℕ) : c (2 * j) 0 = j.centralBinom := by
  have := c_choose (2 * j) j
  rw [show (2 * (j : ℤ) - ((2 * j : ℕ) : ℤ)) = 0 by push_cast; ring] at this
  rw [this, Nat.centralBinom_eq_two_mul_choose]

lemma c_two_mul_nat (j k : ℕ) : c (2 * j) (2 * (k : ℤ)) = (2 * j).choose (j + k) := by
  by_cases hkj : k ≤ j
  · have h := c_choose (2 * j) (j + k)
    rw [show 2 * ((j + k : ℕ) : ℤ) - ((2 * j : ℕ) : ℤ) = 2 * (k : ℤ) by push_cast; ring] at h
    exact h
  · rw [c_far (2 * j) (2 * (k : ℤ)) (by rw [abs_of_nonneg (by positivity)]; push_cast; omega),
      Nat.choose_eq_zero_of_lt (by omega)]

lemma c_two_mul (j : ℕ) (u : ℤ) : c (2 * j) (2 * u) = (2 * j).choose (j + u.natAbs) := by
  rcases le_or_gt 0 u with hu | hu
  · have h : u = (u.natAbs : ℤ) := (Int.natAbs_of_nonneg hu).symm
    conv_lhs => rw [h]
    exact c_two_mul_nat j u.natAbs
  · have h : -u = (u.natAbs : ℤ) := by omega
    rw [← c_symm, show -(2 * u) = 2 * (-u) by ring, h]
    exact c_two_mul_nat j u.natAbs

lemma c_step (t : ℕ) (a b : ℤ) :
    c (t + 1) (a + b) * c (t + 1) (a - b) =
      c t ((a - 1) + b) * c t ((a - 1) - b) + c t ((a + 1) + b) * c t ((a + 1) - b) +
      c t (a + (b - 1)) * c t (a - (b - 1)) + c t (a + (b + 1)) * c t (a - (b + 1)) := by
  simp only [c]
  rw [show a - 1 + b = a + b - 1 by ring, show a - 1 - b = a - b - 1 by ring,
    show a + 1 + b = a + b + 1 by ring, show a + 1 - b = a - b + 1 by ring,
    show a + (b - 1) = a + b - 1 by ring, show a - (b - 1) = a - b + 1 by ring,
    show a + (b + 1) = a + b + 1 by ring, show a - (b + 1) = a - b - 1 by ring]
  ring

def stepsF : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

lemma steps_eq : steps = (stepsF : Set (ℤ × ℤ)) := by
  simp [steps, stepsF]

lemma prob_step {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) (S : Set (ℤ × ℤ)) :
    ℙ (X k ⁻¹' S) = (4 : ℝ≥0∞)⁻¹ * Measure.count (steps ∩ S) := by
  have hu : Measure.map (X k) ℙ = ProbabilityTheory.cond Measure.count steps := hX.isUniform k
  rw [← Measure.map_apply (hX.measurable k) (Set.to_countable S).measurableSet, hu,
    ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet, steps_eq,
    Measure.count_apply_finset]
  rfl

lemma prob_step_eq {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) {e : ℤ × ℤ} (he : e ∈ steps) :
    ℙ (X k ⁻¹' {e}) = (4 : ℝ≥0∞)⁻¹ := by
  rw [prob_step hX, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr he),
    Measure.count_singleton, mul_one]

lemma prob_step_bad {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) : ℙ (X k ⁻¹' stepsᶜ) = 0 := by
  rw [prob_step hX, Set.inter_compl_self, measure_empty, mul_zero]

lemma det_pos (t : ℕ) (z : ℤ × ℤ) : Det t {y | pos y t = z} := fun y y' h hy ↦ by
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rw [← pos_congr h le_rfl, hy]

lemma det_zero (e : ℤ × ℤ) : Det 1 {y | y 0 = e} := fun y y' h hy ↦ by
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rw [← h 0 one_pos, hy]

lemma prob_pos_step {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (t : ℕ) (x e : ℤ × ℤ)
    (he : e ∈ steps) :
    ℙ {ω | path X ω ∈ {y | pos y t = x - e} ∧ sh t (path X ω) ∈ {y | y 0 = e}} =
      ℙ {ω | pos (path X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ := by
  rw [prob_block hX (det_pos t (x - e)) (det_zero e)]
  congr 1
  exact prob_step_eq hX 0 he

lemma prob_pos_le {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) :
    ∀ (t : ℕ) (a b : ℤ), ℙ {ω | pos (path X ω) t = (a, b)} * 4 ^ t ≤
      ((c t (a + b) * c t (a - b) : ℕ) : ℝ≥0∞)
  | 0, a, b => by
    simp only [pow_zero, mul_one]
    by_cases h : (a, b) = 0
    · have ha : a = 0 := congrArg Prod.fst h
      have hb : b = 0 := congrArg Prod.snd h
      subst ha hb
      simp only [c, add_zero, sub_self, if_true, mul_one, Nat.cast_one]
      exact prob_le_one
    · have : {ω | pos (path X ω) 0 = (a, b)} = ∅ := by
        ext ω
        simp only [pos, Finset.range_zero, Finset.sum_empty, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        exact fun h' ↦ h h'.symm
      rw [this, measure_empty]
      simp
  | t + 1, a, b => by
    set x : ℤ × ℤ := (a, b)
    have h1 : ((1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h2 : ((-1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h3 : ((0 : ℤ), (1 : ℤ)) ∈ steps := by simp [steps]
    have h4 : ((0 : ℤ), (-1 : ℤ)) ∈ steps := by simp [steps]
    let E : ℤ × ℤ → Set Ω := fun e ↦
      {ω | path X ω ∈ {y | pos y t = x - e} ∧ sh t (path X ω) ∈ {y | y 0 = e}}
    have hsub : {ω | pos (path X ω) (t + 1) = x} ⊆
        (((E (1, 0) ∪ E (-1, 0)) ∪ E (0, 1)) ∪ E (0, -1)) ∪ X t ⁻¹' stepsᶜ := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, pos_succ] at hω
      by_cases hs : X t ω ∈ steps
      · have hx : pos (path X ω) t = x - X t ω := by rw [← hω]; simp [path]
        have hE : ω ∈ E (X t ω) := ⟨hx, rfl⟩
        simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with h | h | h | h <;> rw [h] at hE <;> simp [hE]
      · exact Or.inr hs
    have hE : ∀ e ∈ steps, ℙ (E e) * 4 ^ (t + 1) ≤
        ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
      intro e he
      apply le_of_eq
      rw [prob_pos_step hX t x e he, pow_succ]
      calc ℙ {ω | pos (path X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ * (4 ^ t * 4)
          = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t * (4 * (4 : ℝ≥0∞)⁻¹) := by ring
        _ = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    have hm : ℙ {ω | pos (path X ω) (t + 1) = x} ≤
        ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1)) := by
      refine (measure_mono hsub).trans ?_
      refine (measure_union_le _ _).trans ?_
      rw [prob_step_bad hX t, add_zero]
      refine (measure_union_le _ _).trans ?_
      gcongr ?_ + _
      refine (measure_union_le _ _).trans ?_
      gcongr ?_ + _
      exact measure_union_le _ _
    calc ℙ {ω | pos (path X ω) (t + 1) = x} * 4 ^ (t + 1)
        ≤ (ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1))) * 4 ^ (t + 1) :=
          by gcongr
      _ = ℙ (E (1, 0)) * 4 ^ (t + 1) + ℙ (E (-1, 0)) * 4 ^ (t + 1) +
          ℙ (E (0, 1)) * 4 ^ (t + 1) + ℙ (E (0, -1)) * 4 ^ (t + 1) := by ring
      _ ≤ ((c t ((a - 1) + b) * c t ((a - 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t ((a + 1) + b) * c t ((a + 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b - 1)) * c t (a - (b - 1)) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b + 1)) * c t (a - (b + 1)) : ℕ) : ℝ≥0∞) := by
        gcongr
        · refine (hE _ h1).trans ?_
          have : x - (1, 0) = (a - 1, b) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
        · refine (hE _ h2).trans ?_
          have : x - (-1, 0) = (a + 1, b) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
        · refine (hE _ h3).trans ?_
          have : x - (0, 1) = (a, b - 1) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
        · refine (hE _ h4).trans ?_
          have : x - (0, -1) = (a, b + 1) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
      _ = ((c (t + 1) (a + b) * c (t + 1) (a - b) : ℕ) : ℝ≥0∞) := by
        rw [c_step]; push_cast; ring

lemma prob_pos_ge {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) :
    ∀ (t : ℕ) (a b : ℤ), ((c t (a + b) * c t (a - b) : ℕ) : ℝ≥0∞) ≤
      ℙ {ω | pos (path X ω) t = (a, b)} * 4 ^ t
  | 0, a, b => by
    simp only [pow_zero, mul_one]
    by_cases h : (a, b) = 0
    · have ha : a = 0 := congrArg Prod.fst h
      have hb : b = 0 := congrArg Prod.snd h
      subst ha hb
      have : {ω | pos (path X ω) 0 = ((0 : ℤ), (0 : ℤ))} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, pos_zero]; rfl
      rw [this, measure_univ]
      simp [c]
    · have hc : c 0 (a + b) * c 0 (a - b) = 0 := by
        simp only [c]
        by_cases ha : a + b = 0
        · have : a - b ≠ 0 := by
            intro hb; apply h; ext <;> simp <;> omega
          simp [this]
        · simp [ha]
      rw [hc]; simp
  | t + 1, a, b => by
    set x : ℤ × ℤ := (a, b)
    let E : ℤ × ℤ → Set Ω := fun e ↦
      {ω | path X ω ∈ {y | pos y t = x - e} ∧ sh t (path X ω) ∈ {y | y 0 = e}}
    have hEm : ∀ e, MeasurableSet (E e) := fun e ↦ meas_block hX (det_pos t _) (det_zero e)
    have hsub : (((E (1, 0) ∪ E (-1, 0)) ∪ E (0, 1)) ∪ E (0, -1)) ⊆
        {ω | pos (path X ω) (t + 1) = x} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, pos_succ]
      have key : ∀ e, ω ∈ E e → pos (path X ω) t + path X ω t = x := by
        rintro e ⟨h1, h2⟩
        simp only [Set.mem_ofPred_eq] at h1 h2
        have : path X ω t = e := h2
        rw [h1, this]; abel
      rcases hω with ((h | h) | h) | h <;> exact key _ h
    have hd : ∀ e e', e ≠ e' → Disjoint (E e) (E e') := by
      intro e e' hne
      rw [Set.disjoint_left]
      rintro ω ⟨-, h1⟩ ⟨-, h2⟩
      exact hne ((show path X ω t = e from h1).symm.trans h2)
    have hsum : ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1)) ≤
        ℙ {ω | pos (path X ω) (t + 1) = x} := by
      refine le_trans (le_of_eq ?_) (measure_mono hsub)
      rw [measure_union _ (hEm _), measure_union _ (hEm _), measure_union _ (hEm _)]
      · exact hd _ _ (by decide)
      · exact Disjoint.union_left (hd _ _ (by decide)) (hd _ _ (by decide))
      · exact Disjoint.union_left (Disjoint.union_left (hd _ _ (by decide))
          (hd _ _ (by decide))) (hd _ _ (by decide))
    have hE : ∀ e ∈ steps, ℙ (E e) * 4 ^ (t + 1) =
        ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
      intro e he
      rw [prob_pos_step hX t x e he, pow_succ]
      calc ℙ {ω | pos (path X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ * (4 ^ t * 4)
          = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t * (4 * (4 : ℝ≥0∞)⁻¹) := by ring
        _ = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    have h1 : ((1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h2 : ((-1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h3 : ((0 : ℤ), (1 : ℤ)) ∈ steps := by simp [steps]
    have h4 : ((0 : ℤ), (-1 : ℤ)) ∈ steps := by simp [steps]
    calc ((c (t + 1) (a + b) * c (t + 1) (a - b) : ℕ) : ℝ≥0∞)
        = ((c t ((a - 1) + b) * c t ((a - 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t ((a + 1) + b) * c t ((a + 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b - 1)) * c t (a - (b - 1)) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b + 1)) * c t (a - (b + 1)) : ℕ) : ℝ≥0∞) := by
          rw [c_step]; push_cast; ring
      _ ≤ ℙ (E (1, 0)) * 4 ^ (t + 1) + ℙ (E (-1, 0)) * 4 ^ (t + 1) +
          ℙ (E (0, 1)) * 4 ^ (t + 1) + ℙ (E (0, -1)) * 4 ^ (t + 1) := by
        rw [hE _ h1, hE _ h2, hE _ h3, hE _ h4]
        gcongr
        · have : x - (1, 0) = (a - 1, b) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
        · have : x - (-1, 0) = (a + 1, b) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
        · have : x - (0, 1) = (a, b - 1) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
        · have : x - (0, -1) = (a, b + 1) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
      _ = (ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1))) * 4 ^ (t + 1) := by ring
      _ ≤ ℙ {ω | pos (path X ω) (t + 1) = x} * 4 ^ (t + 1) := by gcongr

noncomputable def p {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (z : ℤ × ℤ) (t : ℕ) : ℝ :=
  (ℙ {ω | pos (path X ω) t = z}).toReal

lemma p_nonneg {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (z : ℤ × ℤ) (t : ℕ) :
    0 ≤ p X z t := ENNReal.toReal_nonneg

lemma p_le_one {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (X : ℕ → Ω → ℤ × ℤ) (z : ℤ × ℤ) (t : ℕ) : p X z t ≤ 1 := by
  unfold p
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := (ℙ : Measure Ω)))

lemma p_count {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (a b : ℤ) (t : ℕ) :
    p X (a, b) t * 4 ^ t = (c t (a + b) : ℝ) * (c t (a - b) : ℝ) := by
  have h := le_antisymm (prob_pos_le hX t a b) (prob_pos_ge hX t a b)
  have he := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, Nat.cast_mul] at he
  simpa only [p, show (4 : ℝ≥0∞).toReal = 4 by norm_num] using he

lemma p_zero_at {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (_hX : IsSimpleRandomWalkSteps X) (z : ℤ × ℤ) :
    p X z 0 = if z = 0 then 1 else 0 := by
  unfold p
  split_ifs with hz
  · subst hz
    have : {ω : Ω | pos (path X ω) 0 = 0} = Set.univ := by
      ext ω; simp [pos_zero]
    rw [this, measure_univ, ENNReal.toReal_one]
  · have : {ω : Ω | pos (path X ω) 0 = z} = ∅ := by
      ext ω; simp [pos_zero, Ne.symm hz]
    rw [this, measure_empty, ENNReal.toReal_zero]

lemma p_step {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (z : ℤ × ℤ) (t : ℕ) :
    p X z (t + 1) = (1 / 4 : ℝ) * ∑ e ∈ stepsF, p X (z - e) t := by
  have h4 : (0 : ℝ) < 4 ^ (t + 1) := by positivity
  apply mul_right_cancel₀ h4.ne'
  rw [p_count hX z.1 z.2 (t + 1), ← Nat.cast_mul, c_step]
  have hs : ∑ e ∈ stepsF, p X (z - e) t =
      p X (z.1 - 1, z.2) t + p X (z.1 + 1, z.2) t +
      p X (z.1, z.2 - 1) t + p X (z.1, z.2 + 1) t := by
    have : stepsF =
        insert (1, 0) (insert (-1, 0) (insert (0, 1) {(0, -1)})) := rfl
    rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have e1 : z - (1, 0) = (z.1 - 1, z.2) := by ext <;> simp
    have e2 : z - (-1, 0) = (z.1 + 1, z.2) := by ext <;> simp
    have e3 : z - (0, 1) = (z.1, z.2 - 1) := by ext <;> simp
    have e4 : z - (0, -1) = (z.1, z.2 + 1) := by ext <;> simp
    rw [e1, e2, e3, e4]
    ring
  rw [hs, pow_succ]
  have c1 := p_count hX (z.1 - 1) z.2 t
  have c2 := p_count hX (z.1 + 1) z.2 t
  have c3 := p_count hX z.1 (z.2 - 1) t
  have c4 := p_count hX z.1 (z.2 + 1) t
  push_cast
  linarith

lemma p_neg {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (z : ℤ × ℤ) (t : ℕ) :
    p X (-z) t = p X z t := by
  have h4 : (0 : ℝ) < 4 ^ t := by positivity
  apply mul_right_cancel₀ h4.ne'
  have h1 := p_count hX (-z.1) (-z.2) t
  have h2 := p_count hX z.1 z.2 t
  have hz : (-z.1, -z.2) = -z := by ext <;> simp
  rw [hz] at h1
  rw [h1, h2, show -z.1 + -z.2 = -(z.1 + z.2) by ring,
    show -z.1 - -z.2 = -(z.1 - z.2) by ring, c_symm, c_symm]

/-- Wallis bounds on central binomial squared. -/
lemma cb_sq_le (j : ℕ) (hj : 1 ≤ j) :
    ((j.centralBinom : ℝ)) ^ 2 / 16 ^ j ≤ 1 / (Real.pi * j) := by
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hfac : ((2 * j).factorial : ℝ) = (j.centralBinom : ℝ) * (j.factorial : ℝ) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose, ← h]
    push_cast; ring
  have hcb : (0 : ℝ) < (j.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos j
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hW := Real.Wallis.W_eq_factorial_ratio j
  rw [hfac] at hW
  have hW2 : Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) = 16 ^ j := by
    rw [hW, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    rw [show (16 : ℝ) ^ j = 2 ^ (4 * j) by rw [pow_mul]; norm_num]
    ring
  have hle := Real.Wallis.le_W j
  have h1 : Real.pi * j / (2 * j + 1) ≤ (2 * (j : ℝ) + 1) / (2 * j + 2) * (Real.pi / 2) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * (j : ℝ) + 1) * Real.pi * (2 * j + 1) =
        Real.pi * j * ((2 * j + 2) * 2) + Real.pi := by ring
    rw [this]
    linarith [Real.pi_pos]
  have h2 : Real.pi * j ≤ Real.Wallis.W j * (2 * j + 1) := by
    have := h1.trans hle
    rwa [div_le_iff₀ (by positivity)] at this
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← hW2]
  calc (j.centralBinom : ℝ) ^ 2 * (Real.pi * j)
      ≤ (j.centralBinom : ℝ) ^ 2 * (Real.Wallis.W j * (2 * j + 1)) := by gcongr
    _ = Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) := by ring

lemma cb_sq_ge (j : ℕ) : 1 / (Real.pi * ((j : ℝ) + 1)) ≤ ((j.centralBinom : ℝ)) ^ 2 / 16 ^ j := by
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hfac : ((2 * j).factorial : ℝ) = (j.centralBinom : ℝ) * (j.factorial : ℝ) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose, ← h]
    push_cast; ring
  have hcb : (0 : ℝ) < (j.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos j
  have hW := Real.Wallis.W_eq_factorial_ratio j
  rw [hfac] at hW
  have hW2 : Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) = 16 ^ j := by
    rw [hW, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    rw [show (16 : ℝ) ^ j = 2 ^ (4 * j) by rw [pow_mul]; norm_num]
    ring
  have hle := Real.Wallis.W_le j
  have hpi := Real.pi_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← hW2]
  calc Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1))
      ≤ Real.pi / 2 * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) := by gcongr
    _ ≤ (j.centralBinom : ℝ) ^ 2 * (Real.pi * ((j : ℝ) + 1)) := by nlinarith

/-- Binomial upper and lower Gaussian bounds around `j`. -/
lemma choose_upper_exp (j : ℕ) (hj : 1 ≤ j) :
    ∀ k : ℕ, ((2 * j).choose (j + k) : ℝ) ≤
      (j.centralBinom : ℝ) * Real.exp (-((k : ℝ) ^ 2 / (2 * j)))
  | 0 => by simp [Nat.centralBinom_eq_two_mul_choose]
  | k + 1 => by
    by_cases hkj : j ≤ k
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      positivity
    · push Not at hkj
      have ih := choose_upper_exp j hj k
      have hj' : (0 : ℝ) < j := by exact_mod_cast hj
      have hrec := Nat.choose_succ_right_eq (2 * j) (j + k)
      have hsub : 2 * j - (j + k) = j - k := by omega
      rw [hsub] at hrec
      have hrec' : ((2 * j).choose (j + k + 1) : ℝ) * ((j + k + 1 : ℕ) : ℝ) =
          ((2 * j).choose (j + k) : ℝ) * ((j - k : ℕ) : ℝ) := by exact_mod_cast hrec
      have hpos : (0 : ℝ) < ((j + k + 1 : ℕ) : ℝ) := by positivity
      have hf : ((2 * j).choose (j + (k + 1)) : ℝ) =
          ((2 * j).choose (j + k) : ℝ) * (((j - k : ℕ) : ℝ) / ((j + k + 1 : ℕ) : ℝ)) := by
        rw [show j + (k + 1) = j + k + 1 by omega, mul_div_assoc', eq_div_iff hpos.ne']
        exact hrec'
      rw [hf]
      have hrat : (((j - k : ℕ) : ℝ) / ((j + k + 1 : ℕ) : ℝ)) ≤
          Real.exp (-((2 * (k : ℝ) + 1) / (2 * j))) := by
        have h1 : (((j - k : ℕ) : ℝ) / ((j + k + 1 : ℕ) : ℝ)) ≤
            1 - (2 * (k : ℝ) + 1) / (2 * j) := by
          rw [Nat.cast_sub hkj.le]
          push_cast
          rw [div_le_iff₀ (by positivity)]
          have hk' : (k : ℝ) + 1 ≤ j := by exact_mod_cast hkj
          have hmul : (1 - (2 * (k : ℝ) + 1) / (2 * j)) * (j + k + 1) =
              (j - k) + (2 * k + 1) * (j - k - 1) / (2 * j) := by
            field_simp
            ring
          rw [hmul]
          have hnn : 0 ≤ (2 * (k : ℝ) + 1) * (j - k - 1) / (2 * j) :=
            div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
          linarith
        exact h1.trans (Real.one_sub_le_exp_neg _)
      have hnn : 0 ≤ (((j - k : ℕ) : ℝ) / ((j + k + 1 : ℕ) : ℝ)) := by positivity
      calc ((2 * j).choose (j + k) : ℝ) * (((j - k : ℕ) : ℝ) / ((j + k + 1 : ℕ) : ℝ))
          ≤ ((j.centralBinom : ℝ) * Real.exp (-((k : ℝ) ^ 2 / (2 * j)))) *
              Real.exp (-((2 * (k : ℝ) + 1) / (2 * j))) :=
            mul_le_mul ih hrat hnn (by positivity)
        _ = (j.centralBinom : ℝ) * Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 / (2 * j))) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            push_cast
            ring

lemma choose_near (j : ℕ) (hj : 1 ≤ j) :
    ∀ k : ℕ, k ≤ j →
      (j.centralBinom : ℝ) * (1 - 2 * (k : ℝ) ^ 2 / j) ≤ ((2 * j).choose (j + k) : ℝ)
  | 0, _ => by simp [Nat.centralBinom_eq_two_mul_choose]
  | k + 1, hk => by
    have ih := choose_near j hj k (by omega)
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hrec := Nat.choose_succ_right_eq (2 * j) (j + k)
    have hrec' : ((2 * j).choose (j + k + 1) : ℝ) * ((j + k + 1 : ℕ) : ℝ) =
        ((2 * j).choose (j + k) : ℝ) * ((j - k : ℕ) : ℝ) := by
      have : 2 * j - (j + k) = j - k := by omega
      rw [this] at hrec
      exact_mod_cast hrec
    rw [Nat.cast_sub (show k ≤ j by omega)] at hrec'
    push_cast at hrec'
    have hpos : (0 : ℝ) < j + k + 1 := by positivity
    have hcb : (0 : ℝ) ≤ j.centralBinom := by positivity
    have hf : ((2 * j).choose (j + k + 1) : ℝ) =
        ((2 * j).choose (j + k) : ℝ) * ((j - k) / (j + k + 1)) := by
      rw [mul_div_assoc', eq_div_iff hpos.ne']
      exact hrec'
    rw [show j + (k + 1) = j + k + 1 by ring, hf]
    have hρ : 1 - (2 * k + 1) / (j : ℝ) ≤ ((j : ℝ) - k) / (j + k + 1) := by
      rw [le_div_iff₀ hpos, sub_mul, div_mul_eq_mul_div, one_mul]
      have : (2 * (k : ℝ) + 1) * (j + k + 1) / j ≥ 2 * k + 1 := by
        rw [ge_iff_le, le_div_iff₀ hj']; nlinarith
      linarith
    rcases le_or_gt (1 - 2 * ((k + 1 : ℕ) : ℝ) ^ 2 / j) 0 with hT | hT
    · have hk1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
      have hρ0 : 0 ≤ ((j : ℝ) - k) / (j + k + 1) := div_nonneg (by linarith) (by positivity)
      exact (mul_nonpos_of_nonneg_of_nonpos hcb hT).trans (by positivity)
    have hT' : 2 * ((k + 1 : ℕ) : ℝ) ^ 2 < j := (div_lt_one hj').mp (by linarith)
    push_cast at hT'
    have hb : 0 ≤ 1 - (2 * (k : ℝ) + 1) / j := by
      rw [sub_nonneg, div_le_one hj']; nlinarith
    calc (j.centralBinom : ℝ) * (1 - 2 * ((k + 1 : ℕ) : ℝ) ^ 2 / j)
        ≤ (j.centralBinom : ℝ) * ((1 - 2 * (k : ℝ) ^ 2 / j) * (1 - (2 * k + 1) / (j : ℝ))) := by
          gcongr
          have e : (1 - 2 * (k : ℝ) ^ 2 / j) * (1 - (2 * k + 1) / (j : ℝ)) =
              1 - (2 * k ^ 2 + 2 * k + 1) / j + 2 * k ^ 2 / j * ((2 * k + 1) / j) := by ring
          rw [e]
          have : 0 ≤ 2 * (k : ℝ) ^ 2 / j * ((2 * k + 1) / j) := by positivity
          have h2 : (2 * (k : ℝ) ^ 2 + 2 * k + 1) / j ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 / j := by
            gcongr; push_cast; nlinarith
          linarith
      _ = ((j.centralBinom : ℝ) * (1 - 2 * (k : ℝ) ^ 2 / j)) * (1 - (2 * k + 1) / (j : ℝ)) := by
          ring
      _ ≤ ((2 * j).choose (j + k) : ℝ) * (1 - (2 * k + 1) / (j : ℝ)) := by gcongr
      _ ≤ ((2 * j).choose (j + k) : ℝ) * (((j : ℝ) - k) / (j + k + 1)) := by gcongr

/-- Rotated even sublattice map `rot (u, v) = (u + v, u - v)`. -/
def rot (q : ℤ × ℤ) : ℤ × ℤ := (q.1 + q.2, q.1 - q.2)

def rnorm (q : ℤ × ℤ) : ℕ := max q.1.natAbs q.2.natAbs

lemma rot_zero : rot 0 = 0 := rfl

lemma rot_sub (q₁ q₂ : ℤ × ℤ) : rot (q₁ - q₂) = rot q₁ - rot q₂ := by
  ext <;> simp [rot] <;> ring

lemma rot_injective : Function.Injective rot := by
  intro q₁ q₂ h
  have h1 : q₁.1 + q₁.2 = q₂.1 + q₂.2 := congrArg Prod.fst h
  have h2 : q₁.1 - q₁.2 = q₂.1 - q₂.2 := congrArg Prod.snd h
  ext <;> omega

lemma p_rot_odd {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (q : ℤ × ℤ) (j : ℕ) :
    p X (rot q) (2 * j + 1) = 0 := by
  have h4 : (0 : ℝ) < 4 ^ (2 * j + 1) := by positivity
  have hc := p_count hX (q.1 + q.2) (q.1 - q.2) (2 * j + 1)
  have hsum : (q.1 + q.2) + (q.1 - q.2) = 2 * q.1 := by ring
  rw [hsum, c_odd (2 * j + 1) (2 * q.1) (by push_cast; omega)] at hc
  simp only [Nat.cast_zero, zero_mul] at hc
  exact mul_eq_zero.mp hc |>.resolve_right h4.ne'

lemma p_rot_even {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (q : ℤ × ℤ) (j : ℕ) :
    p X (rot q) (2 * j) =
      (((2 * j).choose (j + q.1.natAbs) : ℝ) * ((2 * j).choose (j + q.2.natAbs) : ℝ)) / 16 ^ j := by
  have hc := p_count hX (q.1 + q.2) (q.1 - q.2) (2 * j)
  rw [show (q.1 + q.2) + (q.1 - q.2) = 2 * q.1 by ring,
    show (q.1 + q.2) - (q.1 - q.2) = 2 * q.2 by ring,
    c_two_mul, c_two_mul, pow_mul, show (4 : ℝ) ^ 2 = 16 by norm_num] at hc
  rw [eq_div_iff (by positivity)]
  exact hc

lemma p_rot_even_le {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (q : ℤ × ℤ) (j : ℕ) (hj : 1 ≤ j) :
    p X (rot q) (2 * j) ≤
      (1 / (Real.pi * j)) * Real.exp (-((rnorm q : ℝ) ^ 2 / (2 * j))) := by
  rw [p_rot_even hX]
  have h1 := choose_upper_exp j hj q.1.natAbs
  have h2 := choose_upper_exp j hj q.2.natAbs
  have hmul : (((2 * j).choose (j + q.1.natAbs) : ℝ) * ((2 * j).choose (j + q.2.natAbs) : ℝ)) ≤
      (j.centralBinom : ℝ) ^ 2 *
        Real.exp (-(((q.1.natAbs : ℝ) ^ 2 + (q.2.natAbs : ℝ) ^ 2) / (2 * j))) := by
    calc (((2 * j).choose (j + q.1.natAbs) : ℝ) * ((2 * j).choose (j + q.2.natAbs) : ℝ))
        ≤ ((j.centralBinom : ℝ) * Real.exp (-((q.1.natAbs : ℝ) ^ 2 / (2 * j)))) *
            ((j.centralBinom : ℝ) * Real.exp (-((q.2.natAbs : ℝ) ^ 2 / (2 * j)))) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (j.centralBinom : ℝ) ^ 2 *
            (Real.exp (-((q.1.natAbs : ℝ) ^ 2 / (2 * j))) *
              Real.exp (-((q.2.natAbs : ℝ) ^ 2 / (2 * j)))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have hr : (rnorm q : ℝ) ^ 2 ≤ (q.1.natAbs : ℝ) ^ 2 + (q.2.natAbs : ℝ) ^ 2 := by
    unfold rnorm
    rcases le_total q.1.natAbs q.2.natAbs with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (q.1.natAbs : ℝ)]
    · rw [max_eq_left h]; nlinarith [sq_nonneg (q.2.natAbs : ℝ)]
  have hexp : Real.exp (-(((q.1.natAbs : ℝ) ^ 2 + (q.2.natAbs : ℝ) ^ 2) / (2 * j))) ≤
      Real.exp (-((rnorm q : ℝ) ^ 2 / (2 * j))) := by
    apply Real.exp_le_exp.mpr
    have : ((rnorm q : ℝ) ^ 2) / (2 * j) ≤
        ((q.1.natAbs : ℝ) ^ 2 + (q.2.natAbs : ℝ) ^ 2) / (2 * j) := by gcongr
    linarith
  calc (((2 * j).choose (j + q.1.natAbs) : ℝ) * ((2 * j).choose (j + q.2.natAbs) : ℝ)) / 16 ^ j
      ≤ ((j.centralBinom : ℝ) ^ 2 *
          Real.exp (-(((q.1.natAbs : ℝ) ^ 2 + (q.2.natAbs : ℝ) ^ 2) / (2 * j)))) / 16 ^ j := by
        gcongr
    _ = ((j.centralBinom : ℝ) ^ 2 / 16 ^ j) *
          Real.exp (-(((q.1.natAbs : ℝ) ^ 2 + (q.2.natAbs : ℝ) ^ 2) / (2 * j))) := by ring
    _ ≤ (1 / (Real.pi * j)) * Real.exp (-((rnorm q : ℝ) ^ 2 / (2 * j))) :=
        mul_le_mul (cb_sq_le j hj) hexp (by positivity) (by positivity)

lemma p_rot_even_ge {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (q : ℤ × ℤ) (j : ℕ)
    (hj : 1 ≤ j) (hr : 4 * (rnorm q) ^ 2 ≤ j) :
    1 / (Real.pi * ((j : ℝ) + 1)) - 4 * (rnorm q : ℝ) ^ 2 / (Real.pi * j * ((j : ℝ) + 1)) ≤
      p X (rot q) (2 * j) := by
  rw [p_rot_even hX]
  have hr1 : q.1.natAbs ≤ rnorm q := le_max_left _ _
  have hr2 : q.2.natAbs ≤ rnorm q := le_max_right _ _
  have h1le : q.1.natAbs ≤ j := by nlinarith
  have h2le : q.2.natAbs ≤ j := by nlinarith
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h4r : 4 * (rnorm q : ℝ) ^ 2 ≤ j := by exact_mod_cast hr
  have hc1 : (j.centralBinom : ℝ) * (1 - 2 * (rnorm q : ℝ) ^ 2 / j) ≤
      ((2 * j).choose (j + q.1.natAbs) : ℝ) := by
    refine le_trans ?_ (choose_near j hj q.1.natAbs h1le)
    gcongr
  have hc2 : (j.centralBinom : ℝ) * (1 - 2 * (rnorm q : ℝ) ^ 2 / j) ≤
      ((2 * j).choose (j + q.2.natAbs) : ℝ) := by
    refine le_trans ?_ (choose_near j hj q.2.natAbs h2le)
    gcongr
  have hpos_f : 0 ≤ 1 - 2 * (rnorm q : ℝ) ^ 2 / j := by
    rw [sub_nonneg, div_le_one hj']; linarith
  have hsq : 1 - 4 * (rnorm q : ℝ) ^ 2 / j ≤ (1 - 2 * (rnorm q : ℝ) ^ 2 / j) ^ 2 := by
    have : (1 - 2 * (rnorm q : ℝ) ^ 2 / j) ^ 2 =
        1 - 4 * (rnorm q : ℝ) ^ 2 / j + (2 * (rnorm q : ℝ) ^ 2 / j) ^ 2 := by ring
    rw [this]; linarith [sq_nonneg (2 * (rnorm q : ℝ) ^ 2 / j)]
  have hnn14 : 0 ≤ 1 - 4 * (rnorm q : ℝ) ^ 2 / j := by
    rw [sub_nonneg, div_le_one hj']; exact h4r
  have hprod : ((j.centralBinom : ℝ) ^ 2 / 16 ^ j) * (1 - 4 * (rnorm q : ℝ) ^ 2 / j) ≤
      (((2 * j).choose (j + q.1.natAbs) : ℝ) * ((2 * j).choose (j + q.2.natAbs) : ℝ)) / 16 ^ j := by
    calc ((j.centralBinom : ℝ) ^ 2 / 16 ^ j) * (1 - 4 * (rnorm q : ℝ) ^ 2 / j)
        ≤ ((j.centralBinom : ℝ) ^ 2 / 16 ^ j) * (1 - 2 * (rnorm q : ℝ) ^ 2 / j) ^ 2 := by gcongr
      _ = (((j.centralBinom : ℝ) * (1 - 2 * (rnorm q : ℝ) ^ 2 / j)) *
            ((j.centralBinom : ℝ) * (1 - 2 * (rnorm q : ℝ) ^ 2 / j))) / 16 ^ j := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul hc1 hc2 (mul_nonneg (by positivity) hpos_f) (by positivity)) (by positivity)
  refine le_trans ?_ hprod
  calc 1 / (Real.pi * ((j : ℝ) + 1)) - 4 * (rnorm q : ℝ) ^ 2 / (Real.pi * j * ((j : ℝ) + 1))
      = (1 / (Real.pi * ((j : ℝ) + 1))) * (1 - 4 * (rnorm q : ℝ) ^ 2 / j) := by
        field_simp [Real.pi_ne_zero]
    _ ≤ ((j.centralBinom : ℝ) ^ 2 / 16 ^ j) * (1 - 4 * (rnorm q : ℝ) ^ 2 / j) :=
        mul_le_mul_of_nonneg_right (cb_sq_ge j) hnn14

/-- Discounted Green function `G_s(z) = ∑_{t ≥ 0} s^t p_t(z)`. -/
noncomputable def green {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (s : ℝ) (z : ℤ × ℤ) : ℝ :=
  ∑' t : ℕ, s ^ t * p X z t

lemma summable_green {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (X : ℕ → Ω → ℤ × ℤ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (z : ℤ × ℤ) :
    Summable (fun t : ℕ ↦ s ^ t * p X z t) :=
  Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hs0 t) (p_nonneg X z t))
    (fun t ↦ mul_le_of_le_one_right (pow_nonneg hs0 t) (p_le_one X z t))
    (summable_geometric_of_lt_one hs0 hs1)

lemma green_nonneg {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) {s : ℝ} (hs0 : 0 ≤ s)
    (z : ℤ × ℤ) : 0 ≤ green X s z :=
  tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hs0 t) (p_nonneg X z t)

lemma green_symm {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (s : ℝ) (z : ℤ × ℤ) :
    green X s (-z) = green X s z := by
  unfold green
  exact tsum_congr fun t ↦ by rw [p_neg hX]

lemma green_step {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (z : ℤ × ℤ) :
    green X s z = (if z = 0 then 1 else 0) +
      s * (1 / 4 : ℝ) * ∑ e ∈ stepsF, green X s (z - e) := by
  have hsum := summable_green X hs0 hs1 z
  unfold green
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, p_zero_at hX]
  congr 1
  have hstep : ∀ t : ℕ, s ^ (t + 1) * p X z (t + 1) =
      s * (1 / 4 : ℝ) * ∑ e ∈ stepsF, s ^ t * p X (z - e) t := by
    intro t
    rw [p_step hX, pow_succ, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  simp_rw [hstep]
  rw [tsum_mul_left, Summable.tsum_finsetSum fun e _ ↦ summable_green X hs0 hs1 (z - e)]

lemma green_rot_eq_even {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (q : ℤ × ℤ) :
    green X s (rot q) = ∑' j : ℕ, (s ^ 2) ^ j * p X (rot q) (2 * j) := by
  have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have hs2_lt : s ^ 2 < 1 := pow_lt_one₀ hs0 hs1 (by decide)
  have hsum_even : Summable (fun j : ℕ ↦ (s ^ 2) ^ j * p X (rot q) (2 * j)) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (pow_nonneg hs2_nn j) (p_nonneg X _ _))
      (fun j ↦ mul_le_of_le_one_right (pow_nonneg hs2_nn j) (p_le_one X _ _))
      (summable_geometric_of_lt_one hs2_nn hs2_lt)
  have hfun : (fun j : ℕ ↦ s ^ (2 * j) * p X (rot q) (2 * j)) =
      fun j : ℕ ↦ (s ^ 2) ^ j * p X (rot q) (2 * j) := funext fun j ↦ by rw [pow_mul]
  have he : HasSum (fun j : ℕ ↦ s ^ (2 * j) * p X (rot q) (2 * j))
      (∑' j : ℕ, (s ^ 2) ^ j * p X (rot q) (2 * j)) := hfun ▸ hsum_even.hasSum
  have ho : HasSum (fun j : ℕ ↦ s ^ (2 * j + 1) * p X (rot q) (2 * j + 1)) 0 := by
    simp [p_rot_odd hX]
  have hall := HasSum.even_add_odd (f := fun t : ℕ ↦ s ^ t * p X (rot q) t) he ho
  rw [add_zero] at hall
  exact hall.tsum_eq

/-- Uniform upper and lower bounds on `green X (1 - 1 / M) (rot q)`. -/
lemma green_zero_le {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {M : ℕ} (hM : 2 ≤ M) :
    green X (1 - 1 / (M : ℝ)) 0 ≤ Real.log M / Real.pi + 2 := by
  set s : ℝ := 1 - 1 / (M : ℝ)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hs0 : 0 ≤ s := by dsimp [s]; rw [sub_nonneg, div_le_one hM0]; exact hM1
  have hs1 : s < 1 := by dsimp [s]; linarith [one_div_pos.mpr hM0]
  have hs2_lt : s ^ 2 < 1 := pow_lt_one₀ hs0 hs1 (by decide)
  have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have heq := green_rot_eq_even hX hs0 hs1 0
  rw [rot_zero] at heq
  have hsum_even : Summable (fun j : ℕ ↦ (s ^ 2) ^ j * p X 0 (2 * j)) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (pow_nonneg hs2_nn j) (p_nonneg X 0 _))
      (fun j ↦ mul_le_of_le_one_right (pow_nonneg hs2_nn j) (p_le_one X 0 _))
      (summable_geometric_of_lt_one hs2_nn hs2_lt)
  rw [heq, hsum_even.tsum_eq_zero_add]
  have hp0 : (s ^ 2) ^ 0 * p X 0 (2 * 0) ≤ 1 := by simp [p_le_one]
  have hser := Real.hasSum_pow_div_log_of_abs_lt_one (x := s ^ 2)
    (by rwa [abs_of_nonneg hs2_nn])
  have hle_term : ∀ j : ℕ, (s ^ 2) ^ (j + 1) * p X 0 (2 * (j + 1)) ≤
      (1 / Real.pi) * ((s ^ 2) ^ (j + 1) / ((j : ℝ) + 1)) := by
    intro j
    have h := p_rot_even_le hX 0 (j + 1) (by omega)
    have h0 : rnorm 0 = 0 := rfl
    rw [rot_zero, h0] at h
    have h' : p X 0 (2 * (j + 1)) ≤ 1 / (Real.pi * ((j : ℝ) + 1)) := by simpa using h
    calc (s ^ 2) ^ (j + 1) * p X 0 (2 * (j + 1))
        ≤ (s ^ 2) ^ (j + 1) * (1 / (Real.pi * ((j : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h' (pow_nonneg hs2_nn _)
      _ = (1 / Real.pi) * ((s ^ 2) ^ (j + 1) / ((j : ℝ) + 1)) := by
          field_simp [Real.pi_ne_zero]
  have hsum_tail := ((summable_nat_add_iff 1).mpr hsum_even).tsum_le_tsum hle_term
    (hser.summable.mul_left _)
  rw [tsum_mul_left, hser.tsum_eq] at hsum_tail
  have h1s2 : 1 / (M : ℝ) ≤ 1 - s ^ 2 := by
    have : 1 - s ^ 2 = (1 / (M : ℝ)) * (2 - 1 / (M : ℝ)) := by dsimp [s]; ring
    rw [this]
    have : 1 / (M : ℝ) ≤ 1 := div_le_one_of_le₀ hM1 hM0.le
    nlinarith [one_div_pos.mpr hM0]
  have hlog : -Real.log (1 - s ^ 2) ≤ Real.log M := by
    have := Real.log_le_log (one_div_pos.mpr hM0) h1s2
    rw [one_div, Real.log_inv] at this
    linarith
  have hpi := Real.pi_pos
  have : (1 / Real.pi) * (-Real.log (1 - s ^ 2)) ≤ Real.log M / Real.pi := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hlog hpi.le
  linarith

lemma green_zero_ge {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {M : ℕ} (hM : 2 ≤ M) :
    Real.log M / Real.pi - 1 ≤ green X (1 - 1 / (M : ℝ)) 0 := by
  set s : ℝ := 1 - 1 / (M : ℝ)
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hs0 : 0 ≤ s := by dsimp [s]; rw [sub_nonneg, div_le_one hM0]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith [one_div_pos.mpr hM0]
  have hs2_lt : s ^ 2 < 1 := pow_lt_one₀ hs0 hs1 (by decide)
  have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have heq := green_rot_eq_even hX hs0 hs1 0
  rw [rot_zero] at heq
  have hser := Real.hasSum_pow_div_log_of_abs_lt_one (x := s ^ 2)
    (by rwa [abs_of_nonneg hs2_nn])
  have hsum_even : Summable (fun j : ℕ ↦ (s ^ 2) ^ j * p X 0 (2 * j)) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (pow_nonneg hs2_nn j) (p_nonneg X 0 _))
      (fun j ↦ mul_le_of_le_one_right (pow_nonneg hs2_nn j) (p_le_one X 0 _))
      (summable_geometric_of_lt_one hs2_nn hs2_lt)
  have hge_term : ∀ j : ℕ, (1 / Real.pi) * ((s ^ 2) ^ (j + 1) / ((j : ℝ) + 1)) ≤
      (s ^ 2) ^ j * p X 0 (2 * j) := by
    intro j
    have hp : 1 / (Real.pi * ((j : ℝ) + 1)) ≤ p X 0 (2 * j) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp only [Nat.cast_zero, zero_add, mul_one, mul_zero, p_zero_at hX, ↓reduceIte]
        rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
      · have h := p_rot_even_ge hX 0 j hj (by simp [rnorm])
        simpa [rot_zero, rnorm] using h
    calc (1 / Real.pi) * ((s ^ 2) ^ (j + 1) / ((j : ℝ) + 1))
        = (s ^ 2) ^ j * s ^ 2 * (1 / (Real.pi * ((j : ℝ) + 1))) := by
          rw [pow_succ]; field_simp [Real.pi_ne_zero]
      _ ≤ (s ^ 2) ^ j * 1 * p X 0 (2 * j) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs2_lt.le (pow_nonneg hs2_nn j)) hp
            (by positivity) (by positivity)
      _ = (s ^ 2) ^ j * p X 0 (2 * j) := by ring
  have htsum_ge := (hser.summable.mul_left _).tsum_le_tsum hge_term hsum_even
  rw [tsum_mul_left, hser.tsum_eq, ← heq] at htsum_ge
  have h1s2 : 1 - s ^ 2 ≤ 2 / (M : ℝ) := by
    have : 1 - s ^ 2 = 2 / (M : ℝ) - 1 / (M : ℝ) ^ 2 := by dsimp [s]; ring
    rw [this]; linarith [show 0 ≤ 1 / (M : ℝ) ^ 2 by positivity]
  have hpos1s2 : 0 < 1 - s ^ 2 := by linarith
  have hlog : Real.log M - Real.log 2 ≤ -Real.log (1 - s ^ 2) := by
    have := Real.log_le_log hpos1s2 h1s2
    rw [Real.log_div (by norm_num) hM0.ne'] at this
    linarith
  have hpi := Real.pi_pos
  have hlog2 : Real.log 2 / Real.pi ≤ 1 := by
    rw [div_le_one hpi]
    linarith [Real.log_two_lt_d9, Real.pi_gt_three]
  have : (Real.log M - Real.log 2) / Real.pi ≤ (1 / Real.pi) * (-Real.log (1 - s ^ 2)) := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hlog hpi.le
  rw [sub_div] at this
  linarith

lemma green_rot_le {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {M : ℕ} (hM : 2 ≤ M)
    (q : ℤ × ℤ) (hq : 1 ≤ rnorm q) :
    green X (1 - 1 / (M : ℝ)) (rot q) ≤
      max 0 (Real.log ((M : ℝ) / (rnorm q : ℝ) ^ 2) / Real.pi) + 2 := by
  set s : ℝ := 1 - 1 / (M : ℝ)
  set r : ℕ := rnorm q
  have hr1 : 1 ≤ r := hq
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hs0 : 0 ≤ s := by dsimp [s]; rw [sub_nonneg, div_le_one hM0]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith [one_div_pos.mpr hM0]
  have hs2_lt : s ^ 2 < 1 := pow_lt_one₀ hs0 hs1 (by decide)
  have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have hpi := Real.pi_pos
  have heq := green_rot_eq_even hX hs0 hs1 q
  have hsum_even : Summable (fun j : ℕ ↦ (s ^ 2) ^ j * p X (rot q) (2 * j)) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (pow_nonneg hs2_nn j) (p_nonneg X _ _))
      (fun j ↦ mul_le_of_le_one_right (pow_nonneg hs2_nn j) (p_le_one X _ _))
      (summable_geometric_of_lt_one hs2_nn hs2_lt)
  rw [heq, ← hsum_even.sum_add_tsum_nat_add (r ^ 2 + 1)]
  -- Prefix j = 0 .. r^2
  have hp0 : p X (rot q) 0 = 0 := by
    rw [p_zero_at hX, if_neg]
    intro hz
    have hq0 : q = 0 := rot_injective (hz.trans rot_zero.symm)
    subst hq0
    simp [r, rnorm] at hr1
  have hpref : ∑ j ∈ Finset.range (r ^ 2 + 1), (s ^ 2) ^ j * p X (rot q) (2 * j) ≤ 1 := by
    rw [Finset.sum_range_succ', pow_zero, one_mul, mul_zero, hp0, add_zero]
    have hterm : ∀ j ∈ Finset.range (r ^ 2),
        (s ^ 2) ^ (j + 1) * p X (rot q) (2 * (j + 1)) ≤ 2 / (Real.pi * (r : ℝ) ^ 2) := by
      intro j _
      have hj1 : 1 ≤ j + 1 := by omega
      have hp := p_rot_even_le hX q (j + 1) hj1
      have hexp : Real.exp (-((r : ℝ) ^ 2 / (2 * ((j + 1 : ℕ) : ℝ)))) ≤
          (2 * ((j + 1 : ℕ) : ℝ)) / (r : ℝ) ^ 2 := by
        set x := (r : ℝ) ^ 2 / (2 * ((j + 1 : ℕ) : ℝ))
        have hx : 0 < x := by positivity
        have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
        rw [Real.exp_neg, show (2 * ((j + 1 : ℕ) : ℝ)) / (r : ℝ) ^ 2 = x⁻¹ by dsimp [x]; field_simp]
        exact inv_anti₀ hx h1
      calc (s ^ 2) ^ (j + 1) * p X (rot q) (2 * (j + 1))
          ≤ 1 * ((1 / (Real.pi * ((j + 1 : ℕ) : ℝ))) *
              Real.exp (-((r : ℝ) ^ 2 / (2 * ((j + 1 : ℕ) : ℝ))))) :=
            mul_le_mul (pow_le_one₀ hs2_nn hs2_lt.le) hp (p_nonneg _ _ _) zero_le_one
        _ ≤ (1 / (Real.pi * ((j + 1 : ℕ) : ℝ))) * ((2 * ((j + 1 : ℕ) : ℝ)) / (r : ℝ) ^ 2) := by
            rw [one_mul]; gcongr
        _ = 2 / (Real.pi * (r : ℝ) ^ 2) := by field_simp [hpi.ne']
    calc ∑ j ∈ Finset.range (r ^ 2), (s ^ 2) ^ (j + 1) * p X (rot q) (2 * (j + 1))
        ≤ ∑ _ ∈ Finset.range (r ^ 2), 2 / (Real.pi * (r : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = 2 / Real.pi := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow]
          field_simp [hpi.ne', hr_pos.ne']
      _ ≤ 1 := by rw [div_le_one hpi]; linarith [Real.pi_gt_three]
  -- Tail j ≥ r^2 + 1
  have h1s2 : 1 / (M : ℝ) ≤ 1 - s ^ 2 := by
    have : 1 - s ^ 2 = (1 / (M : ℝ)) * (2 - 1 / (M : ℝ)) := by dsimp [s]; ring
    rw [this]
    have : 1 / (M : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hM0.le
    nlinarith [one_div_pos.mpr hM0]
  by_cases hrM : r ^ 2 ≤ M
  · have hser := Real.hasSum_pow_div_log_of_abs_lt_one (x := s ^ 2)
      (by rwa [abs_of_nonneg hs2_nn])
    have htail_le : (∑' k : ℕ, (s ^ 2) ^ (k + (r ^ 2 + 1)) * p X (rot q) (2 * (k + (r ^ 2 + 1)))) ≤
        (1 / Real.pi) * ∑' k : ℕ, (s ^ 2) ^ (k + r ^ 2 + 1) / ((k + r ^ 2 : ℕ) + 1 : ℝ) := by
      rw [← tsum_mul_left]
      refine ((summable_nat_add_iff (r ^ 2 + 1)).mpr hsum_even).tsum_le_tsum (fun k ↦ ?_)
        (((summable_nat_add_iff (r ^ 2)).mpr hser.summable).mul_left _)
      have hp := p_rot_even_le hX q (k + (r ^ 2 + 1)) (by omega)
      have hexp1 : Real.exp (-((r : ℝ) ^ 2 / (2 * ((k + (r ^ 2 + 1) : ℕ) : ℝ)))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      calc (s ^ 2) ^ (k + (r ^ 2 + 1)) * p X (rot q) (2 * (k + (r ^ 2 + 1)))
          ≤ (s ^ 2) ^ (k + (r ^ 2 + 1)) * (1 / (Real.pi * ((k + (r ^ 2 + 1) : ℕ) : ℝ)) * 1) :=
            mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity)))
              (pow_nonneg hs2_nn _)
        _ = (1 / Real.pi) * ((s ^ 2) ^ (k + r ^ 2 + 1) / ((k + r ^ 2 : ℕ) + 1 : ℝ)) := by
            rw [show k + (r ^ 2 + 1) = (k + r ^ 2) + 1 by omega]
            push_cast
            field_simp [hpi.ne']
    have hsplit := hser.summable.sum_add_tsum_nat_add (r ^ 2)
    rw [hser.tsum_eq] at hsplit
    have hs2_ge : ∀ m : ℕ, 1 - 2 * (m : ℝ) / M ≤ (s ^ 2) ^ m := by
      intro m
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      have hsub : 1 - 2 / (M : ℝ) ≤ s ^ 2 := by
        have : s ^ 2 = 1 - 2 / (M : ℝ) + 1 / (M : ℝ) ^ 2 := by dsimp [s]; ring
        rw [this]; linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) ^ 2 by positivity]
      by_cases hmM : 1 - 2 / (M : ℝ) < 0
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
        have h2m : 2 / (M : ℝ) ≤ 2 * (m : ℝ) / M := by
          rw [div_le_div_iff_of_pos_right hM0]; linarith
        have hpow0 : 0 ≤ (s ^ 2) ^ m := pow_nonneg hs2_nn m
        linarith
      · push Not at hmM
        have hb := one_add_mul_le_pow (a := -(2 / (M : ℝ))) (by linarith) m
        calc 1 - 2 * (m : ℝ) / M = 1 + (m : ℝ) * (-(2 / (M : ℝ))) := by ring
          _ ≤ (1 + -(2 / (M : ℝ))) ^ m := hb
          _ ≤ (s ^ 2) ^ m := pow_le_pow_left₀ hmM hsub m
    have hsum_low : Real.log ((r : ℝ) ^ 2) - 2 ≤
        ∑ j ∈ Finset.range (r ^ 2), (s ^ 2) ^ (j + 1) / ((j : ℝ) + 1) := by
      have h1 : ∑ j ∈ Finset.range (r ^ 2), (1 / ((j : ℝ) + 1) - 2 / (M : ℝ)) ≤
          ∑ j ∈ Finset.range (r ^ 2), (s ^ 2) ^ (j + 1) / ((j : ℝ) + 1) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hg := hs2_ge (j + 1)
        push_cast at hg
        calc 1 / ((j : ℝ) + 1) - 2 / (M : ℝ)
            = (1 - 2 * ((j : ℝ) + 1) / M) / ((j : ℝ) + 1) := by field_simp
          _ ≤ (s ^ 2) ^ (j + 1) / ((j : ℝ) + 1) :=
              div_le_div_of_nonneg_right hg (by positivity)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have hharm : ∑ j ∈ Finset.range (r ^ 2), 1 / ((j : ℝ) + 1) = (harmonic (r ^ 2) : ℝ) := by
        simp [harmonic, Rat.cast_sum]
      rw [hharm] at h1
      have hhl := log_add_one_le_harmonic (r ^ 2)
      push_cast at hhl
      have hrM' : (r : ℝ) ^ 2 * (2 / (M : ℝ)) ≤ 2 := by
        rw [mul_div_assoc', div_le_iff₀ hM0]
        have : (r : ℝ) ^ 2 ≤ M := by exact_mod_cast hrM
        linarith
      have hlogr : Real.log ((r : ℝ) ^ 2) ≤ Real.log ((r : ℝ) ^ 2 + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      push_cast at h1
      linarith
    have hlogM : -Real.log (1 - s ^ 2) ≤ Real.log M := by
      have := Real.log_le_log (one_div_pos.mpr hM0) h1s2
      rw [one_div, Real.log_inv] at this
      linarith
    have htail2 : (∑' k : ℕ, (s ^ 2) ^ (k + r ^ 2 + 1) / ((k + r ^ 2 : ℕ) + 1 : ℝ)) ≤
        Real.log ((M : ℝ) / (r : ℝ) ^ 2) + 2 := by
      rw [Real.log_div hM0.ne' (by positivity)]
      have hcongr : (∑' k : ℕ, (s ^ 2) ^ (k + r ^ 2 + 1) / ((k + r ^ 2 : ℕ) + 1 : ℝ)) =
          ∑' k : ℕ, (s ^ 2) ^ (k + r ^ 2 + 1) / (((k + r ^ 2 : ℕ) : ℝ) + 1) := rfl
      linarith [hsplit, hsum_low, hlogM]
    have htail3 : (1 / Real.pi) * (Real.log ((M : ℝ) / (r : ℝ) ^ 2) + 2) ≤
        max 0 (Real.log ((M : ℝ) / (r : ℝ) ^ 2) / Real.pi) + 1 := by
      have h2pi : 2 / Real.pi ≤ 1 := by rw [div_le_one hpi]; linarith [Real.pi_gt_three]
      have hmax : Real.log ((M : ℝ) / (r : ℝ) ^ 2) / Real.pi ≤
          max 0 (Real.log ((M : ℝ) / (r : ℝ) ^ 2) / Real.pi) := le_max_right _ _
      have : (1 / Real.pi) * (Real.log ((M : ℝ) / (r : ℝ) ^ 2) + 2) =
          Real.log ((M : ℝ) / (r : ℝ) ^ 2) / Real.pi + 2 / Real.pi := by ring
      linarith
    have := htail_le.trans ((mul_le_mul_of_nonneg_left htail2 (by positivity)).trans htail3)
    linarith
  · push Not at hrM
    have htail_geom : (∑' k : ℕ, (s ^ 2) ^ (k + (r ^ 2 + 1)) * p X (rot q) (2 * (k + (r ^ 2 + 1)))) ≤
        (1 / (Real.pi * M)) * ∑' k : ℕ, (s ^ 2) ^ k := by
      rw [← tsum_mul_left]
      refine ((summable_nat_add_iff (r ^ 2 + 1)).mpr hsum_even).tsum_le_tsum (fun k ↦ ?_)
        ((summable_geometric_of_lt_one hs2_nn hs2_lt).mul_left _)
      have hp := p_rot_even_le hX q (k + (r ^ 2 + 1)) (by omega)
      have hexp1 : Real.exp (-((r : ℝ) ^ 2 / (2 * ((k + (r ^ 2 + 1) : ℕ) : ℝ)))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hm_ge : (M : ℝ) ≤ ((k + (r ^ 2 + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have hpow_le : (s ^ 2) ^ (k + (r ^ 2 + 1)) ≤ (s ^ 2) ^ k :=
        pow_le_pow_of_le_one hs2_nn hs2_lt.le (by omega)
      calc (s ^ 2) ^ (k + (r ^ 2 + 1)) * p X (rot q) (2 * (k + (r ^ 2 + 1)))
          ≤ (s ^ 2) ^ k * ((1 / (Real.pi * ((k + (r ^ 2 + 1) : ℕ) : ℝ))) * 1) :=
            mul_le_mul hpow_le (hp.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity)))
              (p_nonneg _ _ _) (pow_nonneg hs2_nn k)
        _ ≤ (s ^ 2) ^ k * (1 / (Real.pi * M)) := by
            rw [mul_one]; gcongr
        _ = (1 / (Real.pi * M)) * (s ^ 2) ^ k := by ring
    rw [tsum_geometric_of_lt_one hs2_nn hs2_lt] at htail_geom
    have hpos1s2 : 0 < 1 - s ^ 2 := sub_pos.mpr hs2_lt
    have h1 : (1 / (Real.pi * M)) * (1 - s ^ 2)⁻¹ ≤ 1 := by
      have : (1 - s ^ 2)⁻¹ ≤ (M : ℝ) := by
        rw [inv_le_comm₀ hpos1s2 hM0]
        simpa [one_div] using h1s2
      calc (1 / (Real.pi * M)) * (1 - s ^ 2)⁻¹ ≤ (1 / (Real.pi * M)) * M := by gcongr
        _ = 1 / Real.pi := by field_simp [hpi.ne', hM0.ne']
        _ ≤ 1 := by rw [div_le_one hpi]; linarith [Real.pi_gt_three]
    have hmax0 : 0 ≤ max 0 (Real.log ((M : ℝ) / (r : ℝ) ^ 2) / Real.pi) := le_max_left _ _
    linarith

lemma hasSum_tel (J : ℕ) (hJ : 1 ≤ J) :
    HasSum (fun k : ℕ ↦ 1 / (((k + J : ℕ) : ℝ) * (((k + J : ℕ) : ℝ) + 1))) (1 / (J : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity)]
  have hsum_eq : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, 1 / (((k + J : ℕ) : ℝ) * (((k + J : ℕ) : ℝ) + 1))) =
        1 / (J : ℝ) - 1 / ((n + J : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hk1 : (0 : ℝ) < ((n + J : ℕ) : ℝ) := by positivity
      have hk2 : (0 : ℝ) < ((n + J : ℕ) : ℝ) + 1 := by positivity
      have hcast : ((n + 1 + J : ℕ) : ℝ) = ((n + J : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; field_simp [hk1.ne', hk2.ne']; ring
  simp_rw [hsum_eq]
  have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + J : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat (J - 1))
    refine hcomp.congr fun n ↦ ?_
    dsimp; congr 1
    have : n + (J - 1) + 1 = n + J := by omega
    exact_mod_cast this
  simpa using tendsto_const_nhds.sub htend

lemma green_rot_ge {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {M : ℕ} (hM : 2 ≤ M)
    (q : ℤ × ℤ) (hq : 1 ≤ rnorm q) :
    Real.log ((M : ℝ) / (rnorm q : ℝ) ^ 2) / Real.pi - 3 ≤
      green X (1 - 1 / (M : ℝ)) (rot q) := by
  set s : ℝ := 1 - 1 / (M : ℝ)
  set r : ℕ := rnorm q
  have hr1 : 1 ≤ r := hq
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hs0 : 0 ≤ s := by dsimp [s]; rw [sub_nonneg, div_le_one hM0]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith [one_div_pos.mpr hM0]
  have hs2_lt : s ^ 2 < 1 := pow_lt_one₀ hs0 hs1 (by decide)
  have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have hpi := Real.pi_pos
  have heq := green_rot_eq_even hX hs0 hs1 q
  have hsum_even : Summable (fun j : ℕ ↦ (s ^ 2) ^ j * p X (rot q) (2 * j)) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (pow_nonneg hs2_nn j) (p_nonneg X _ _))
      (fun j ↦ mul_le_of_le_one_right (pow_nonneg hs2_nn j) (p_le_one X _ _))
      (summable_geometric_of_lt_one hs2_nn hs2_lt)
  obtain ⟨J, hJ_eq⟩ : ∃ J : ℕ, J = 4 * r ^ 2 := ⟨4 * r ^ 2, rfl⟩
  have hJ1 : 1 ≤ J := by rw [hJ_eq]; nlinarith
  have hJ_pos : (0 : ℝ) < J := by exact_mod_cast hJ1
  have htail_le_green :
      (∑' k : ℕ, (s ^ 2) ^ (k + J) * p X (rot q) (2 * (k + J))) ≤ green X s (rot q) := by
    rw [heq, ← hsum_even.sum_add_tsum_nat_add J]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (pow_nonneg hs2_nn j) (p_nonneg _ _ _))
  -- Lower bound each term at j = k + J
  have hser := Real.hasSum_pow_div_log_of_abs_lt_one (x := s ^ 2)
    (by rwa [abs_of_nonneg hs2_nn])
  have htel := hasSum_tel J hJ1
  have hsA : Summable (fun k : ℕ ↦
      (1 / Real.pi) * ((s ^ 2) ^ (k + J + 1) / (((k + J : ℕ) : ℝ) + 1))) :=
    ((summable_nat_add_iff J).mpr hser.summable).mul_left _
  have hsB : Summable (fun k : ℕ ↦
      ((J : ℝ) / Real.pi) * (1 / (((k + J : ℕ) : ℝ) * (((k + J : ℕ) : ℝ) + 1)))) :=
    htel.summable.mul_left _
  have hterm_ge : ∀ k : ℕ,
      (1 / Real.pi) * ((s ^ 2) ^ (k + J + 1) / (((k + J : ℕ) : ℝ) + 1)) -
        ((J : ℝ) / Real.pi) * (1 / (((k + J : ℕ) : ℝ) * (((k + J : ℕ) : ℝ) + 1))) ≤
      (s ^ 2) ^ (k + J) * p X (rot q) (2 * (k + J)) := by
    intro k
    have hp := p_rot_even_ge hX q (k + J) (by omega) (by rw [hJ_eq]; dsimp [r]; omega)
    have hmul := mul_le_mul_of_nonneg_left hp (pow_nonneg hs2_nn (k + J))
    refine le_trans ?_ hmul
    rw [mul_sub]
    have h1 : (1 / Real.pi) * ((s ^ 2) ^ (k + J + 1) / (((k + J : ℕ) : ℝ) + 1)) ≤
        (s ^ 2) ^ (k + J) * (1 / (Real.pi * (((k + J : ℕ) : ℝ) + 1))) := by
      calc (1 / Real.pi) * ((s ^ 2) ^ (k + J + 1) / (((k + J : ℕ) : ℝ) + 1))
          = (s ^ 2) ^ (k + J) * s ^ 2 * (1 / (Real.pi * (((k + J : ℕ) : ℝ) + 1))) := by
            rw [pow_succ]; field_simp [hpi.ne']
        _ ≤ (s ^ 2) ^ (k + J) * 1 * (1 / (Real.pi * (((k + J : ℕ) : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hs2_lt.le (pow_nonneg hs2_nn _)) (by positivity)
        _ = _ := by ring
    have hJ_cast : (J : ℝ) = 4 * (r : ℝ) ^ 2 := by rw [hJ_eq]; push_cast; ring
    have h2 : (s ^ 2) ^ (k + J) *
        (4 * (r : ℝ) ^ 2 / (Real.pi * ((k + J : ℕ) : ℝ) * (((k + J : ℕ) : ℝ) + 1))) ≤
        ((J : ℝ) / Real.pi) * (1 / (((k + J : ℕ) : ℝ) * (((k + J : ℕ) : ℝ) + 1))) := by
      have hpow1 : (s ^ 2) ^ (k + J) ≤ 1 := pow_le_one₀ hs2_nn hs2_lt.le
      have hk1 : (0 : ℝ) < ((k + J : ℕ) : ℝ) := by positivity
      calc (s ^ 2) ^ (k + J) *
            (4 * (r : ℝ) ^ 2 / (Real.pi * ((k + J : ℕ) : ℝ) * (((k + J : ℕ) : ℝ) + 1)))
          ≤ 1 * (4 * (r : ℝ) ^ 2 / (Real.pi * ((k + J : ℕ) : ℝ) * (((k + J : ℕ) : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hpow1 (by positivity)
        _ = ((J : ℝ) / Real.pi) * (1 / (((k + J : ℕ) : ℝ) * (((k + J : ℕ) : ℝ) + 1))) := by
            rw [hJ_cast]; field_simp [hpi.ne', hk1.ne']
    linarith only [h1, h2]
  have htsum := (hsA.sub hsB).tsum_le_tsum hterm_ge ((summable_nat_add_iff J).mpr hsum_even)
  rw [hsA.tsum_sub hsB, tsum_mul_left, tsum_mul_left, htel.tsum_eq] at htsum
  have hsplit := hser.summable.sum_add_tsum_nat_add J
  rw [hser.tsum_eq] at hsplit
  have hsumJ_le : ∑ j ∈ Finset.range J, (s ^ 2) ^ (j + 1) / ((j : ℝ) + 1) ≤
      1 + Real.log (J : ℝ) := by
    calc ∑ j ∈ Finset.range J, (s ^ 2) ^ (j + 1) / ((j : ℝ) + 1)
        ≤ ∑ j ∈ Finset.range J, 1 / ((j : ℝ) + 1) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact div_le_div_of_nonneg_right (pow_le_one₀ hs2_nn hs2_lt.le) (by positivity)
      _ = (harmonic J : ℝ) := by simp [harmonic, Rat.cast_sum]
      _ ≤ 1 + Real.log J := harmonic_le_one_add_log J
  have h1s2 : 1 - s ^ 2 ≤ 2 / (M : ℝ) := by
    have : 1 - s ^ 2 = 2 / (M : ℝ) - 1 / (M : ℝ) ^ 2 := by dsimp [s]; ring
    rw [this]; linarith only [show 0 ≤ 1 / (M : ℝ) ^ 2 by positivity]
  have hpos1s2 : 0 < 1 - s ^ 2 := by
    have : 1 - s ^ 2 = (1 / (M : ℝ)) * (2 - 1 / (M : ℝ)) := by dsimp [s]; ring
    have h1M : 1 / (M : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hM0.le
    rw [this]; nlinarith [one_div_pos.mpr hM0]
  have hlogM : Real.log M - Real.log 2 ≤ -Real.log (1 - s ^ 2) := by
    have := Real.log_le_log hpos1s2 h1s2
    rw [Real.log_div (by norm_num) hM0.ne'] at this
    linarith only [this]
  have hlogJ : Real.log (J : ℝ) = 2 * Real.log 2 + Real.log ((r : ℝ) ^ 2) := by
    have : (J : ℝ) = 2 ^ 2 * (r : ℝ) ^ 2 := by rw [hJ_eq]; push_cast; ring
    rw [this, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  have hA_low : Real.log ((M : ℝ) / (r : ℝ) ^ 2) - (1 + 3 * Real.log 2) ≤
      ∑' k : ℕ, (s ^ 2) ^ (k + J + 1) / (((k + J : ℕ) : ℝ) + 1) := by
    rw [Real.log_div hM0.ne' (by positivity)]
    linarith only [hsplit, hsumJ_le, hlogM, hlogJ]
  have hB_eq : ((J : ℝ) / Real.pi) * (1 / (J : ℝ)) = 1 / Real.pi := by
    field_simp [hpi.ne', hJ_pos.ne']
  rw [hB_eq] at htsum
  have hc3 : (2 + 3 * Real.log 2) / Real.pi ≤ 3 := by
    rw [div_le_iff₀ hpi]
    linarith only [Real.log_two_lt_d9, Real.pi_gt_three]
  have hA_div : Real.log ((M : ℝ) / (r : ℝ) ^ 2) / Real.pi - (1 + 3 * Real.log 2) / Real.pi ≤
      (1 / Real.pi) * ∑' k : ℕ, (s ^ 2) ^ (k + J + 1) / (((k + J : ℕ) : ℝ) + 1) := by
    rw [← sub_div, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hA_low hpi.le
  have hsumc : (1 + 3 * Real.log 2) / Real.pi + 1 / Real.pi = (2 + 3 * Real.log 2) / Real.pi := by ring
  linarith only [htail_le_green, htsum, hA_div, hc3, hsumc]

/- ### Section 3: Discrete Feynman–Kac Super-Solution Bound -/

/-- Multiplicative functional `∏_{j=0}^k u(x + pos y j)`. -/
def prodWalk (u : ℤ × ℤ → ℝ) (x : ℤ × ℤ) (y : ℕ → ℤ × ℤ) : ℕ → ℝ
  | 0 => u x
  | k + 1 => u x * prodWalk u (x + y 0) (sh 1 y) k

lemma prodWalk_eq_prod (u : ℤ × ℤ → ℝ) :
    ∀ (k : ℕ) (x : ℤ × ℤ) (y : ℕ → ℤ × ℤ),
      prodWalk u x y k = ∏ j ∈ Finset.range (k + 1), u (x + pos y j)
  | 0, x, y => by simp [prodWalk, pos]
  | k + 1, x, y => by
    rw [prodWalk, prodWalk_eq_prod u k]
    conv_rhs => rw [Finset.prod_range_succ', pos_zero, add_zero, mul_comm]
    refine congrArg (u x * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
    have hp := pos_shift y 1 j
    have hp1 : pos y 1 = y 0 := by simp [pos]
    rw [Nat.add_comm j 1, hp, hp1, add_assoc]

/-- Shifted local time at `z` for walk starting at `x`. -/
def locShift (x : ℤ × ℤ) (y : ℕ → ℤ × ℤ) (k : ℕ) (z : ℤ × ℤ) : ℕ :=
  ((Finset.range (k + 1)).filter fun j ↦ x + pos y j = z).card

lemma prodWalk_eq_finset_pow {F : Finset (ℤ × ℤ)} {u : ℤ × ℤ → ℝ}
    (hu1 : ∀ z, z ∉ F → u z = 1) (x : ℤ × ℤ) (y : ℕ → ℤ × ℤ) (k : ℕ) :
    prodWalk u x y k = ∏ z ∈ F, (u z) ^ (locShift x y k z) := by
  classical
  rw [prodWalk_eq_prod]
  have hsplit : ∏ j ∈ Finset.range (k + 1), u (x + pos y j) =
      (∏ j ∈ (Finset.range (k + 1)).filter (fun j ↦ x + pos y j ∈ F), u (x + pos y j)) *
      (∏ j ∈ (Finset.range (k + 1)).filter (fun j ↦ x + pos y j ∉ F), u (x + pos y j)) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have h1 : ∏ j ∈ (Finset.range (k + 1)).filter (fun j ↦ x + pos y j ∉ F), u (x + pos y j) = 1 :=
    Finset.prod_eq_one fun j hj ↦ hu1 _ (Finset.mem_filter.mp hj).2
  rw [hsplit, h1, mul_one]
  have hbi := Finset.prod_fiberwise_of_maps_to
    (s := (Finset.range (k + 1)).filter (fun j ↦ x + pos y j ∈ F))
    (t := F) (g := fun j ↦ x + pos y j)
    (fun j hj ↦ (Finset.mem_filter.mp hj).2) (fun j ↦ u (x + pos y j))
  rw [← hbi]
  refine Finset.prod_congr rfl fun z hz ↦ ?_
  have hfilt : ((Finset.range (k + 1)).filter (fun j ↦ x + pos y j ∈ F)).filter
      (fun j ↦ x + pos y j = z) = (Finset.range (k + 1)).filter (fun j ↦ x + pos y j = z) := by
    ext j
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hr, _⟩, he⟩ ↦ ⟨hr, he⟩, fun ⟨hr, he⟩ ↦ ⟨⟨hr, he.symm ▸ hz⟩, he⟩⟩
  rw [hfilt, Finset.prod_congr rfl (fun j hj ↦ congrArg u (Finset.mem_filter.mp hj).2),
    Finset.prod_const]
  rfl

lemma prodWalk_congr (u : ℤ × ℤ → ℝ) (x : ℤ × ℤ) {k : ℕ} {y y' : ℕ → ℤ × ℤ}
    (h : ∀ i < k, y i = y' i) : prodWalk u x y k = prodWalk u x y' k := by
  rw [prodWalk_eq_prod, prodWalk_eq_prod]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [pos_congr h (by omega)]

def cons (e : ℤ × ℤ) (y : ℕ → ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => e
  | i + 1 => y i

lemma cons_zero (e : ℤ × ℤ) (y : ℕ → ℤ × ℤ) : cons e y 0 = e := rfl

lemma sh_one_cons (e : ℤ × ℤ) (y : ℕ → ℤ × ℤ) : sh 1 (cons e y) = y :=
  funext fun i ↦ by simp [sh, cons, Nat.add_comm 1 i]

noncomputable def expWalk (u : ℤ × ℤ → ℝ) : ℕ → (ℤ × ℤ) → ℝ
  | 0, x => u x
  | k + 1, x => u x * (1 / 4 : ℝ) * ∑ e ∈ stepsF, expWalk u k (x + e)

lemma markov_chernoff {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {u : ℤ × ℤ → ℝ}
    (hu : ∀ z, 0 < u z) :
    ∀ (k : ℕ) (x : ℤ × ℤ) {A : Set (ℕ → ℤ × ℤ)} (_hA : Det k A) {B : ℝ} (_hB0 : 0 ≤ B)
      (_hBA : ∀ y ∈ A, B ≤ prodWalk u x y k),
      B * (ℙ {ω | path X ω ∈ A}).toReal ≤ expWalk u k x
  | 0, x, A, _, B, hB0, hBA => by
    by_cases hne : ∃ ω : Ω, path X ω ∈ A
    · obtain ⟨ω₀, hω₀⟩ := hne
      have hBu : B ≤ u x := hBA (path X ω₀) hω₀
      have hp1 : (ℙ {ω | path X ω ∈ A}).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := (ℙ : Measure Ω)))
      calc B * (ℙ {ω | path X ω ∈ A}).toReal ≤ B * 1 := mul_le_mul_of_nonneg_left hp1 hB0
        _ = B := mul_one B
        _ ≤ expWalk u 0 x := hBu
    · have hemp : {ω : Ω | path X ω ∈ A} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hne ⟨ω, h⟩
      rw [hemp, measure_empty, ENNReal.toReal_zero, mul_zero]
      exact (hu x).le
  | k + 1, x, A, hA, B, hB0, hBA => by
    let A_slice (e : ℤ × ℤ) : Set (ℕ → ℤ × ℤ) := {y' | cons e y' ∈ A}
    have hdet_slice : ∀ e, Det k (A_slice e) := fun e y₁ y₂ hy hmem ↦ by
      refine hA (cons e y₁) (cons e y₂) (fun i hi ↦ ?_) hmem
      rcases i with _ | i
      · rfl
      · exact hy i (by omega)
    have hB_slice : ∀ e, ∀ y' ∈ A_slice e, B / u x ≤ prodWalk u (x + e) y' k := by
      intro e y' hy'
      have h := hBA (cons e y') hy'
      rw [prodWalk, cons_zero, sh_one_cons] at h
      rwa [div_le_iff₀' (hu x)]
    have ih : ∀ e ∈ stepsF,
        B * (ℙ {ω | path X ω ∈ A_slice e}).toReal ≤ u x * expWalk u k (x + e) := by
      intro e _
      have h := markov_chernoff hX hu k (x + e) (hdet_slice e) (div_nonneg hB0 (hu x).le)
        (hB_slice e)
      have hmul := mul_le_mul_of_nonneg_left h (hu x).le
      rwa [← mul_assoc, mul_div_cancel₀ _ (hu x).ne'] at hmul
    let E (e : ℤ × ℤ) : Set Ω :=
      {ω | path X ω ∈ {y | y 0 = e} ∧ sh 1 (path X ω) ∈ A_slice e}
    have hsub : {ω | path X ω ∈ A} ⊆
        (((E (1, 0) ∪ E (-1, 0)) ∪ E (0, 1)) ∪ E (0, -1)) ∪ X 0 ⁻¹' stepsᶜ := by
      intro ω hω
      by_cases hs : X 0 ω ∈ steps
      · have hE : ω ∈ E (X 0 ω) := by
          refine ⟨rfl, hA (path X ω) (cons (X 0 ω) (sh 1 (path X ω))) (fun i _ ↦ ?_) hω⟩
          rcases i with _ | i
          · rfl
          · simp [cons, sh, Nat.add_comm 1 i]
        simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with h | h | h | h <;> rw [h] at hE <;> simp [hE]
      · exact Or.inr hs
    have hprobE : ∀ e ∈ steps, ℙ (E e) = (4 : ℝ≥0∞)⁻¹ * ℙ {ω | path X ω ∈ A_slice e} := by
      intro e he
      rw [prob_block hX (det_zero e) (hdet_slice e),
        show {ω | path X ω ∈ {y : ℕ → ℤ × ℤ | y 0 = e}} = X 0 ⁻¹' {e} from rfl,
        prob_step_eq hX 0 he]
    have hm : ℙ {ω | path X ω ∈ A} ≤
        ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1)) := by
      refine (measure_mono hsub).trans ?_
      refine (measure_union_le _ _).trans ?_
      rw [prob_step_bad hX 0, add_zero]
      refine (measure_union_le _ _).trans ?_
      gcongr ?_ + _
      refine (measure_union_le _ _).trans ?_
      gcongr ?_ + _
      exact measure_union_le _ _
    have hfinE : ∀ e ∈ steps, ℙ (E e) ≠ ⊤ := fun e _ ↦ measure_ne_top ℙ _
    have hs1 : ((1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have hs2 : ((-1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have hs3 : ((0 : ℤ), (1 : ℤ)) ∈ steps := by simp [steps]
    have hs4 : ((0 : ℤ), (-1 : ℤ)) ∈ steps := by simp [steps]
    have hsum_ne_top :
        ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1)) ≠ ⊤ := by
      simp [ENNReal.add_eq_top, hfinE _ hs1, hfinE _ hs2, hfinE _ hs3, hfinE _ hs4]
    have hm_real : (ℙ {ω | path X ω ∈ A}).toReal ≤
        (1 / 4 : ℝ) * ∑ e ∈ stepsF, (ℙ {ω | path X ω ∈ A_slice e}).toReal := by
      have htr := ENNReal.toReal_mono hsum_ne_top hm
      have hF : stepsF = insert (1, 0) (insert (-1, 0) (insert (0, 1) {(0, -1)})) := rfl
      rw [hF, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [ENNReal.toReal_add (by simp [ENNReal.add_eq_top, hfinE _ hs1, hfinE _ hs2, hfinE _ hs3])
          (hfinE _ hs4),
        ENNReal.toReal_add (by simp [ENNReal.add_eq_top, hfinE _ hs1, hfinE _ hs2]) (hfinE _ hs3),
        ENNReal.toReal_add (hfinE _ hs1) (hfinE _ hs2),
        hprobE _ hs1, hprobE _ hs2, hprobE _ hs3, hprobE _ hs4] at htr
      simp only [ENNReal.toReal_mul, ENNReal.toReal_inv,
        show (4 : ℝ≥0∞).toReal = 4 by norm_num] at htr
      linarith
    calc B * (ℙ {ω | path X ω ∈ A}).toReal
        ≤ B * ((1 / 4 : ℝ) * ∑ e ∈ stepsF, (ℙ {ω | path X ω ∈ A_slice e}).toReal) :=
          mul_le_mul_of_nonneg_left hm_real hB0
      _ = (1 / 4 : ℝ) * ∑ e ∈ stepsF, B * (ℙ {ω | path X ω ∈ A_slice e}).toReal := by
          rw [← mul_assoc, mul_comm B, mul_assoc, Finset.mul_sum]
      _ ≤ (1 / 4 : ℝ) * ∑ e ∈ stepsF, u x * expWalk u k (x + e) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum ih) (by positivity)
      _ = expWalk u (k + 1) x := by
          rw [expWalk, ← Finset.mul_sum]; ring

lemma sum_stepsF_add_eq_sub (f : ℤ × ℤ → ℝ) (z : ℤ × ℤ) :
    ∑ e ∈ stepsF, f (z + e) = ∑ e ∈ stepsF, f (z - e) := by
  have hF : stepsF = insert (1, 0) (insert (-1, 0) (insert (0, 1) {(0, -1)})) := rfl
  rw [hF, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have e1 : z + (1, 0) = z - (-1, 0) := by ext <;> dsimp <;> omega
  have e2 : z + (-1, 0) = z - (1, 0) := by ext <;> dsimp <;> omega
  have e3 : z + (0, 1) = z - (0, -1) := by ext <;> dsimp <;> omega
  have e4 : z + (0, -1) = z - (0, 1) := by ext <;> dsimp <;> omega
  rw [e1, e2, e3, e4]
  ring

noncomputable def trialPsi {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ)
    (s : ℝ) (F : Finset (ℤ × ℤ)) (coeff : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : ℝ :=
  1 / (1 - s) + ∑ z ∈ F, coeff z * green X s (x - z)

lemma trialPsi_step {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (F : Finset (ℤ × ℤ)) (coeff : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    1 + s * (1 / 4 : ℝ) * ∑ e ∈ stepsF, trialPsi X s F coeff (x + e) =
      trialPsi X s F coeff x - if x ∈ F then coeff x else 0 := by
  unfold trialPsi
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.ne'
  rw [Finset.sum_add_distrib, Finset.sum_const, show stepsF.card = 4 by decide, nsmul_eq_mul,
    Finset.sum_comm]
  have hinner : ∀ z ∈ F,
      s * (1 / 4 : ℝ) * ∑ e ∈ stepsF, coeff z * green X s (x + e - z) =
        coeff z * (green X s (x - z) - if x = z then 1 else 0) := by
    intro z _
    have heq : (∑ e ∈ stepsF, coeff z * green X s (x + e - z)) =
        coeff z * ∑ e ∈ stepsF, green X s ((x - z) + e) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have : x + e - z = (x - z) + e := by abel
      rw [this]
    rw [heq, sum_stepsF_add_eq_sub]
    have hg := green_step hX hs0 hs1 (x - z)
    have hxz : (x - z = 0) ↔ (x = z) := sub_eq_zero
    simp only [hxz] at hg
    rw [hg]; ring
  rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl hinner]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  have hdelta : (∑ z ∈ F, if x = z then coeff z else 0) = if x ∈ F then coeff x else 0 := by
    by_cases hx : x ∈ F
    · rw [if_pos hx, Finset.sum_eq_single x (fun z _ hzx ↦ if_neg hzx.symm)
        (fun hnx ↦ absurd hx hnx), if_pos rfl]
    · rw [if_neg hx]
      exact Finset.sum_eq_zero fun z hz ↦ by simp [show x ≠ z from fun h ↦ hx (h ▸ hz)]
  rw [hdelta]
  have hconst : 1 + s * (1 / 4 : ℝ) * ((4 : ℕ) * (1 / (1 - s))) = 1 / (1 - s) := by
    push_cast; field_simp [h1s]; ring
  linarith

lemma expWalk_sum_le_trialPsi {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {F : Finset (ℤ × ℤ)} {u coeff : ℤ × ℤ → ℝ}
    (hu_pos : ∀ x, 0 < u x) (hu_out : ∀ x, x ∉ F → u x = 1)
    (hpsi_nn : ∀ x, 0 ≤ trialPsi X s F coeff x)
    (hpsi_in : ∀ x ∈ F, (1 - (u x)⁻¹) * trialPsi X s F coeff x ≤ coeff x) :
    ∀ (K : ℕ) (x : ℤ × ℤ),
      (∑ k ∈ Finset.range (K + 1), s ^ k * expWalk u k x) ≤ trialPsi X s F coeff x := by
  have hsuper : ∀ x,
      u x * (1 + s * (1 / 4 : ℝ) * ∑ e ∈ stepsF, trialPsi X s F coeff (x + e)) ≤
        trialPsi X s F coeff x := by
    intro x
    rw [trialPsi_step hX hs0 hs1 F coeff x]
    by_cases hx : x ∈ F
    · rw [if_pos hx]
      have hc := hpsi_in x hx
      have h1 : trialPsi X s F coeff x - coeff x ≤ (u x)⁻¹ * trialPsi X s F coeff x := by
        linarith [show (1 - (u x)⁻¹) * trialPsi X s F coeff x =
          trialPsi X s F coeff x - (u x)⁻¹ * trialPsi X s F coeff x by ring]
      have hmul := mul_le_mul_of_nonneg_left h1 (hu_pos x).le
      rwa [← mul_assoc, mul_inv_cancel₀ (hu_pos x).ne', one_mul] at hmul
    · rw [if_neg hx, sub_zero, hu_out x hx, one_mul]
  intro K
  induction K with
  | zero =>
    intro x
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, expWalk]
    have hnn : 0 ≤ s * (1 / 4 : ℝ) * ∑ e ∈ stepsF, trialPsi X s F coeff (x + e) :=
      mul_nonneg (mul_nonneg hs0 (by positivity)) (Finset.sum_nonneg fun e _ ↦ hpsi_nn _)
    calc u x = u x * 1 := (mul_one _).symm
      _ ≤ u x * (1 + s * (1 / 4 : ℝ) * ∑ e ∈ stepsF, trialPsi X s F coeff (x + e)) :=
          mul_le_mul_of_nonneg_left (by linarith) (hu_pos x).le
      _ ≤ trialPsi X s F coeff x := hsuper x
  | succ K ih =>
    intro x
    rw [Finset.sum_range_succ', pow_zero, one_mul, expWalk]
    have hrec : (∑ k ∈ Finset.range (K + 1), s ^ (k + 1) * expWalk u (k + 1) x) =
        u x * (s * (1 / 4 : ℝ) *
          ∑ e ∈ stepsF, ∑ k ∈ Finset.range (K + 1), s ^ k * expWalk u k (x + e)) := by
      have h1 : ∀ k, s ^ (k + 1) * expWalk u (k + 1) x =
          u x * (s * (1 / 4 : ℝ)) * ∑ e ∈ stepsF, s ^ k * expWalk u k (x + e) := by
        intro k
        rw [expWalk, pow_succ]
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by ring
      simp_rw [h1]
      rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
    rw [hrec]
    have hsum_le : (∑ e ∈ stepsF, ∑ k ∈ Finset.range (K + 1), s ^ k * expWalk u k (x + e)) ≤
        ∑ e ∈ stepsF, trialPsi X s F coeff (x + e) :=
      Finset.sum_le_sum fun e _ ↦ ih (x + e)
    calc u x * (s * (1 / 4 : ℝ) *
            ∑ e ∈ stepsF, ∑ k ∈ Finset.range (K + 1), s ^ k * expWalk u k (x + e)) + u x
        = u x * (1 + s * (1 / 4 : ℝ) *
            ∑ e ∈ stepsF, ∑ k ∈ Finset.range (K + 1), s ^ k * expWalk u k (x + e)) := by ring
      _ ≤ u x * (1 + s * (1 / 4 : ℝ) * ∑ e ∈ stepsF, trialPsi X s F coeff (x + e)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) (hu_pos x).le
          exact mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hs0 (by positivity))
      _ ≤ trialPsi X s F coeff x := hsuper x

lemma feynman_kac_chernoff {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {F : Finset (ℤ × ℤ)} {u coeff : ℤ × ℤ → ℝ}
    (hu_pos : ∀ x, 0 < u x) (hu_out : ∀ x, x ∉ F → u x = 1)
    (hpsi_nn : ∀ x, 0 ≤ trialPsi X s F coeff x)
    (hpsi_in : ∀ x ∈ F, (1 - (u x)⁻¹) * trialPsi X s F coeff x ≤ coeff x)
    {A : ℕ → Set (ℕ → ℤ × ℤ)} (hA : ∀ k, Det k (A k))
    {B : ℝ} (hB0 : 0 ≤ B) (hBA : ∀ k, ∀ y ∈ A k, B ≤ prodWalk u 0 y k) (K : ℕ) :
    B * (∑ k ∈ Finset.range (K + 1), s ^ k * (ℙ {ω | path X ω ∈ A k}).toReal) ≤
      1 / (1 - s) + ∑ z ∈ F, coeff z * green X s z := by
  rw [Finset.mul_sum]
  have hstep : ∀ k ∈ Finset.range (K + 1),
      B * (s ^ k * (ℙ {ω | path X ω ∈ A k}).toReal) ≤ s ^ k * expWalk u k 0 := by
    intro k _
    have hm := markov_chernoff hX hu_pos k 0 (hA k) hB0 (hBA k)
    calc B * (s ^ k * (ℙ {ω | path X ω ∈ A k}).toReal)
        = s ^ k * (B * (ℙ {ω | path X ω ∈ A k}).toReal) := by ring
      _ ≤ s ^ k * expWalk u k 0 := mul_le_mul_of_nonneg_left hm (pow_nonneg hs0 k)
  refine (Finset.sum_le_sum hstep).trans ?_
  refine (expWalk_sum_le_trialPsi hX hs0 hs1 hu_pos hu_out hpsi_nn hpsi_in K 0).trans ?_
  apply le_of_eq
  unfold trialPsi
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [zero_sub, green_symm hX]

/- ### Section 4: Single-Site Local Time Lower Bound via Renewal Identity -/

lemma locShift_zero_mono {y : ℕ → ℤ × ℤ} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (z : ℤ × ℤ) :
    locShift 0 y t₁ z ≤ locShift 0 y t₂ z := by
  unfold locShift
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ ht)))

lemma locShift_zero_succ (y : ℕ → ℤ × ℤ) (t : ℕ) (z : ℤ × ℤ) :
    locShift 0 y (t + 1) z = locShift 0 y t z + if pos y (t + 1) = z then 1 else 0 := by
  simp only [locShift, zero_add]
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · exact Finset.card_insert_of_notMem (by simp)
  · rw [add_zero]

lemma locShift_zero_zero (y : ℕ → ℤ × ℤ) (z : ℤ × ℤ) :
    locShift 0 y 0 z = if z = 0 then 1 else 0 := by
  simp only [locShift, zero_add, Finset.range_one, Finset.filter_singleton, pos_zero]
  split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

/-- `m`-th visit to `z` occurs at time `t`. -/
def hitAt (m : ℕ) (z : ℤ × ℤ) (t : ℕ) : Set (ℕ → ℤ × ℤ) :=
  {y | pos y t = z ∧ locShift 0 y t z = m}

/-- First return to `0` occurs at time `t ≥ 1`. -/
def retAt (t : ℕ) : Set (ℕ → ℤ × ℤ) :=
  {y | 1 ≤ t ∧ pos y t = 0 ∧ locShift 0 y t 0 = 2}

lemma det_hitAt (m : ℕ) (z : ℤ × ℤ) (t : ℕ) : Det t (hitAt m z t) := fun y y' h hy ↦ by
  rcases hy with ⟨hp, hl⟩
  refine ⟨by rw [← pos_congr h le_rfl, hp], ?_⟩
  rw [← hl]
  simp only [locShift, zero_add]
  congr 1
  refine Finset.filter_congr fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [pos_congr h (by omega)]

lemma det_retAt (t : ℕ) : Det t (retAt t) := fun y y' h hy ↦ by
  rcases hy with ⟨ht, hp, hl⟩
  refine ⟨ht, by rw [← pos_congr h le_rfl, hp], ?_⟩
  rw [← hl]
  simp only [locShift, zero_add]
  congr 1
  refine Finset.filter_congr fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [pos_congr h (by omega)]

lemma hitAt_disjoint {m : ℕ} (_hm : 1 ≤ m) (z : ℤ × ℤ) {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) :
    Disjoint (hitAt m z t₁) (hitAt m z t₂) := by
  rw [Set.disjoint_left]
  intro y h1 h2
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · have hm1 : m ≤ locShift 0 y (t₂ - 1) z := by
      rw [← h1.2]
      exact locShift_zero_mono (by omega) z
    have hsucc := locShift_zero_succ y (t₂ - 1) z
    rw [show t₂ - 1 + 1 = t₂ by omega, if_pos h2.1, h2.2] at hsucc
    omega
  · exact hne heq
  · have hm1 : m ≤ locShift 0 y (t₁ - 1) z := by
      rw [← h2.2]
      exact locShift_zero_mono (by omega) z
    have hsucc := locShift_zero_succ y (t₁ - 1) z
    rw [show t₁ - 1 + 1 = t₁ by omega, if_pos h1.1, h1.2] at hsucc
    omega

lemma retAt_disjoint {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) : Disjoint (retAt t₁) (retAt t₂) := by
  refine (hitAt_disjoint (by omega : 1 ≤ 2) 0 hne).mono ?_ ?_
  · exact fun y hy ↦ ⟨hy.2.1, hy.2.2⟩
  · exact fun y hy ↦ ⟨hy.2.1, hy.2.2⟩

lemma hitAt_subset_locShift {m : ℕ} (z : ℤ × ℤ) {t M : ℕ} (ht : t ≤ M) :
    hitAt m z t ⊆ {y | m ≤ locShift 0 y M z} := by
  intro y hy
  exact hy.2 ▸ locShift_zero_mono ht z

lemma pos_eq_biUnion_hitAt_one (z : ℤ × ℤ) (n : ℕ) :
    {y : ℕ → ℤ × ℤ | pos y n = z} =
      ⋃ t ∈ Finset.range (n + 1), {y | y ∈ hitAt 1 z t ∧ sh t y ∈ {y' | pos y' (n - t) = 0}} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · intro hn
    let S := (Finset.range (n + 1)).filter fun k ↦ pos y k = z
    have hne : S.Nonempty := ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩⟩
    let t := S.min' hne
    have htS : t ∈ S := S.min'_mem hne
    have htn : t ≤ n := by have := (Finset.mem_filter.mp htS).1; rw [Finset.mem_range] at this; omega
    have hpt : pos y t = z := (Finset.mem_filter.mp htS).2
    have hfilt : (Finset.range (t + 1)).filter (fun j ↦ (0 : ℤ × ℤ) + pos y j = z) = {t} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, zero_add, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hpj⟩
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpj⟩
        have htj : t ≤ j := S.min'_le j hjS
        omega
      · rintro rfl
        exact ⟨by omega, hpt⟩
    refine ⟨t, by omega, ⟨hpt, ?_⟩, ?_⟩
    · simp only [locShift, hfilt, Finset.card_singleton]
    · have hsh := pos_shift y t (n - t)
      rw [show t + (n - t) = n by omega, hn, hpt] at hsh
      exact add_left_cancel (hsh.symm.trans (add_zero z).symm)
  · rintro ⟨t, ht, ⟨hpt, _⟩, hsh⟩
    have := pos_shift y t (n - t)
    rw [show t + (n - t) = n by omega, hpt, hsh, add_zero] at this
    exact this

lemma pos_zero_eq_biUnion_retAt {n : ℕ} (hn : 1 ≤ n) :
    {y : ℕ → ℤ × ℤ | pos y n = 0} =
      ⋃ t ∈ Finset.range (n + 1), {y | y ∈ retAt t ∧ sh t y ∈ {y' | pos y' (n - t) = 0}} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · intro hpn
    let S := (Finset.Icc 1 n).filter fun k ↦ pos y k = 0
    have hne : S.Nonempty := ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, hpn⟩⟩
    let t := S.min' hne
    have htS : t ∈ S := S.min'_mem hne
    have htIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp htS).1
    have hpt : pos y t = 0 := (Finset.mem_filter.mp htS).2
    have hfilt : (Finset.range (t + 1)).filter (fun j ↦ (0 : ℤ × ℤ) + pos y j = 0) = {0, t} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, zero_add, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hpj⟩
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact Or.inl rfl
        · right
          have hjS : j ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hj0, by omega⟩, hpj⟩
          have htj : t ≤ j := S.min'_le j hjS
          omega
      · rintro (rfl | rfl)
        · exact ⟨by omega, pos_zero y⟩
        · exact ⟨by omega, hpt⟩
    refine ⟨t, by omega, ⟨htIcc.1, hpt, ?_⟩, ?_⟩
    · simp only [locShift, hfilt]
      exact Finset.card_pair (by omega)
    · have hsh := pos_shift y t (n - t)
      rw [show t + (n - t) = n by omega, hpn, hpt, zero_add] at hsh
      exact hsh.symm
  · rintro ⟨t, ht, ⟨_, hpt, _⟩, hsh⟩
    have := pos_shift y t (n - t)
    rw [show t + (n - t) = n by omega, hpt, hsh, add_zero] at this
    exact this

lemma hitAt_succ_eq_biUnion {m : ℕ} (hm : 1 ≤ m) (z : ℤ × ℤ) (n : ℕ) :
    hitAt (m + 1) z n =
      ⋃ t ∈ Finset.range (n + 1), {y | y ∈ hitAt m z t ∧ sh t y ∈ retAt (n - t)} := by
  ext y
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨hpn, hln⟩
    let S := (Finset.range n).filter fun k ↦ pos y k = z
    have hfin : (Finset.range (n + 1)).filter (fun j ↦ (0 : ℤ × ℤ) + pos y j = z) =
        insert n S := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, zero_add, Finset.mem_insert, S]
      constructor
      · rintro ⟨hj, hpj⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt, hpj⟩
      · rintro (rfl | ⟨hlt, hpj⟩)
        · exact ⟨Nat.lt_succ_self _, hpn⟩
        · exact ⟨by omega, hpj⟩
    have hcard : S.card = m := by
      have hln' : ((Finset.range (n + 1)).filter fun j ↦ (0 : ℤ × ℤ) + pos y j = z).card = m + 1 :=
        hln
      rw [hfin, Finset.card_insert_of_notMem (by simp [S])] at hln'
      omega
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let t := S.max' hne
    have htS : t ∈ S := S.max'_mem hne
    have htn : t < n := Finset.mem_range.mp (Finset.mem_filter.mp htS).1
    have hpt : pos y t = z := (Finset.mem_filter.mp htS).2
    have hfilt_t : (Finset.range (t + 1)).filter (fun j ↦ (0 : ℤ × ℤ) + pos y j = z) = S := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, zero_add, S]
      constructor
      · rintro ⟨hj, hpj⟩
        exact ⟨by omega, hpj⟩
      · rintro ⟨hj, hpj⟩
        have hjt : j ≤ t := S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hpj⟩)
        exact ⟨by omega, hpj⟩
    have hsh_pos : pos (sh t y) (n - t) = 0 := by
      have hsh := pos_shift y t (n - t)
      rw [show t + (n - t) = n by omega, hpn, hpt] at hsh
      exact add_left_cancel (hsh.symm.trans (add_zero z).symm)
    have hfilt_sh : (Finset.range (n - t + 1)).filter (fun j ↦ (0 : ℤ × ℤ) + pos (sh t y) j = 0) =
        {0, n - t} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, zero_add, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hpj⟩
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact Or.inl rfl
        · by_contra hne_nt
          have hj_lt : j < n - t := by omega
          have hmem : t + j ∈ S := by
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, ?_⟩
            rw [pos_shift, hpt, hpj, add_zero]
          have hle := S.le_max' (t + j) hmem
          omega
      · rintro (rfl | rfl)
        · exact ⟨by omega, pos_zero _⟩
        · exact ⟨by omega, hsh_pos⟩
    refine ⟨t, by omega, ⟨hpt, ?_⟩, ⟨by omega, hsh_pos, ?_⟩⟩
    · simp only [locShift, hfilt_t, hcard]
    · simp only [locShift, hfilt_sh]
      exact Finset.card_pair (by omega)
  · rintro ⟨t, ht, ⟨hpt, hlt⟩, ⟨hnt, hsh_pos, hsh_loc⟩⟩
    have hpn : pos y n = z := by
      rw [show n = t + (n - t) by omega, pos_shift, hpt, hsh_pos, add_zero]
    refine ⟨hpn, ?_⟩
    have hsub : {0, n - t} ⊆
        (Finset.range (n - t + 1)).filter (fun j ↦ (0 : ℤ × ℤ) + pos (sh t y) j = 0) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_range, zero_add]
      rcases hj with rfl | rfl
      · exact ⟨by omega, pos_zero _⟩
      · exact ⟨by omega, hsh_pos⟩
    have heq_sh : (Finset.range (n - t + 1)).filter (fun j ↦ (0 : ℤ × ℤ) + pos (sh t y) j = 0) =
        {0, n - t} := by
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [Finset.card_pair (by omega)]
      exact hsh_loc.le
    have hsplit : (Finset.range (n + 1)).filter (fun j ↦ (0 : ℤ × ℤ) + pos y j = z) =
        insert n ((Finset.range (t + 1)).filter (fun j ↦ (0 : ℤ × ℤ) + pos y j = z)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, zero_add, Finset.mem_insert]
      constructor
      · rintro ⟨hj, hpj⟩
        rcases le_or_gt j t with hjt | htj
        · exact Or.inr ⟨by omega, hpj⟩
        · left
          have hmem : j - t ∈
              (Finset.range (n - t + 1)).filter (fun i ↦ (0 : ℤ × ℤ) + pos (sh t y) i = 0) := by
            simp only [Finset.mem_filter, Finset.mem_range, zero_add]
            refine ⟨by omega, ?_⟩
            have h1 := pos_shift y t (j - t)
            rw [show t + (j - t) = j by omega, hpj, hpt] at h1
            exact add_left_cancel (h1.symm.trans (add_zero z).symm)
          rw [heq_sh, Finset.mem_insert, Finset.mem_singleton] at hmem
          omega
      · rintro (rfl | ⟨hjt, hpj⟩)
        · exact ⟨by omega, hpn⟩
        · exact ⟨by omega, hpj⟩
    have hn_not : n ∉ (Finset.range (t + 1)).filter (fun j ↦ (0 : ℤ × ℤ) + pos y j = z) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hcard : ((Finset.range (n + 1)).filter (fun j ↦ (0 : ℤ × ℤ) + pos y j = z)).card =
        ((Finset.range (t + 1)).filter (fun j ↦ (0 : ℤ × ℤ) + pos y j = z)).card + 1 := by
      rw [hsplit, Finset.card_insert_of_notMem hn_not]
    change ((Finset.range (n + 1)).filter (fun j ↦ (0 : ℤ × ℤ) + pos y j = z)).card = m + 1
    rw [hcard]
    exact congrArg (· + 1) hlt

noncomputable def qHit {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ)
    (m : ℕ) (z : ℤ × ℤ) (t : ℕ) : ℝ :=
  (ℙ {ω | path X ω ∈ hitAt m z t}).toReal

noncomputable def qRet {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (t : ℕ) : ℝ :=
  (ℙ {ω | path X ω ∈ retAt t}).toReal

lemma qHit_nonneg {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (m : ℕ) (z : ℤ × ℤ) (t : ℕ) :
    0 ≤ qHit X m z t := ENNReal.toReal_nonneg

lemma qRet_nonneg {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (t : ℕ) :
    0 ≤ qRet X t := ENNReal.toReal_nonneg

lemma qRet_zero {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) : qRet X 0 = 0 := by
  have hemp : {ω : Ω | path X ω ∈ retAt 0} = ∅ := by
    ext ω; simp [retAt]
  simp [qRet, hemp]

lemma sum_qHit_le_one {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {m : ℕ} (hm : 1 ≤ m)
    (z : ℤ × ℤ) (N : ℕ) : ∑ t ∈ Finset.range N, qHit X m z t ≤ 1 := by
  have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ)
      fun t ↦ {ω : Ω | path X ω ∈ hitAt m z t} := by
    intro t₁ _ t₂ _ hne
    exact (hitAt_disjoint hm z hne).preimage (path X)
  have hmeas : ∀ t ∈ Finset.range N, MeasurableSet {ω : Ω | path X ω ∈ hitAt m z t} := fun t _ ↦ by
    rw [path_eq]; exact det_meas hX (det_hitAt m z t) 0
  have hle : (∑ t ∈ Finset.range N, ℙ {ω | path X ω ∈ hitAt m z t}) ≤ 1 := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact prob_le_one
  have hfin : ∀ t ∈ Finset.range N, ℙ {ω | path X ω ∈ hitAt m z t} ≠ ⊤ :=
    fun _ _ ↦ measure_ne_top ℙ _
  have hr := ENNReal.toReal_mono ENNReal.one_ne_top hle
  rw [ENNReal.toReal_sum hfin, ENNReal.toReal_one] at hr
  exact hr

lemma summable_qHit {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {m : ℕ} (hm : 1 ≤ m) (z : ℤ × ℤ) :
    Summable (qHit X m z) :=
  summable_of_sum_range_le (fun t ↦ qHit_nonneg X m z t) (sum_qHit_le_one hX hm z)

lemma tsum_qHit_le_one {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {m : ℕ} (hm : 1 ≤ m) (z : ℤ × ℤ) :
    ∑' t : ℕ, qHit X m z t ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun t ↦ qHit_nonneg X m z t) (sum_qHit_le_one hX hm z)

lemma sum_qRet_le_one {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (N : ℕ) :
    ∑ t ∈ Finset.range N, qRet X t ≤ 1 := by
  have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ)
      fun t ↦ {ω : Ω | path X ω ∈ retAt t} := fun t₁ _ t₂ _ hne ↦
    (retAt_disjoint hne).preimage (path X)
  have hmeas : ∀ t ∈ Finset.range N, MeasurableSet {ω : Ω | path X ω ∈ retAt t} := fun t _ ↦ by
    rw [path_eq]; exact det_meas hX (det_retAt t) 0
  have hle : (∑ t ∈ Finset.range N, ℙ {ω | path X ω ∈ retAt t}) ≤ 1 := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact prob_le_one
  have hfin : ∀ t ∈ Finset.range N, ℙ {ω | path X ω ∈ retAt t} ≠ ⊤ :=
    fun _ _ ↦ measure_ne_top ℙ _
  have hr := ENNReal.toReal_mono ENNReal.one_ne_top hle
  rw [ENNReal.toReal_sum hfin, ENNReal.toReal_one] at hr
  exact hr

lemma summable_qRet {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) :
    Summable (qRet X) :=
  summable_of_sum_range_le (fun t ↦ qRet_nonneg X t) (sum_qRet_le_one hX)

lemma p_eq_sum_hitAt_one {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (z : ℤ × ℤ) (n : ℕ) :
    p X z n = ∑ t ∈ Finset.range (n + 1), qHit X 1 z t * p X 0 (n - t) := by
  have hset : {ω : Ω | pos (path X ω) n = z} =
      ⋃ t ∈ Finset.range (n + 1),
        {ω | path X ω ∈ hitAt 1 z t ∧ sh t (path X ω) ∈ {y' | pos y' (n - t) = 0}} := by
    ext ω
    have := congrArg (path X ω ∈ ·) (pos_eq_biUnion_hitAt_one z n)
    simpa [Set.mem_iUnion] using this
  have hdisj : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ)
      (fun t ↦ {ω : Ω | path X ω ∈ hitAt 1 z t ∧ sh t (path X ω) ∈ {y' | pos y' (n - t) = 0}}) := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro ω ⟨h1, _⟩ ⟨h2, _⟩
    exact (hitAt_disjoint le_rfl z hne).notMem_of_mem_left h1 h2
  have hmeas : ∀ t ∈ Finset.range (n + 1),
      MeasurableSet {ω : Ω | path X ω ∈ hitAt 1 z t ∧ sh t (path X ω) ∈ {y' | pos y' (n - t) = 0}} :=
    fun t _ ↦ meas_block hX (det_hitAt 1 z t) (det_pos (n - t) 0)
  have hm : ℙ {ω : Ω | pos (path X ω) n = z} =
      ∑ t ∈ Finset.range (n + 1),
        ℙ {ω : Ω | path X ω ∈ hitAt 1 z t ∧ sh t (path X ω) ∈ {y' | pos y' (n - t) = 0}} := by
    rw [hset, measure_biUnion_finset hdisj hmeas]
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ℙ _)] at hr
  refine hr.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
  rw [prob_block hX (det_hitAt 1 z t) (det_pos (n - t) 0), ENNReal.toReal_mul]
  rfl

lemma p_zero_eq_sum_retAt {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {n : ℕ} (hn : 1 ≤ n) :
    p X 0 n = ∑ t ∈ Finset.range (n + 1), qRet X t * p X 0 (n - t) := by
  have hset : {ω : Ω | pos (path X ω) n = 0} =
      ⋃ t ∈ Finset.range (n + 1),
        {ω | path X ω ∈ retAt t ∧ sh t (path X ω) ∈ {y' | pos y' (n - t) = 0}} := by
    ext ω
    have := congrArg (path X ω ∈ ·) (pos_zero_eq_biUnion_retAt hn)
    simpa [Set.mem_iUnion] using this
  have hdisj : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ)
      (fun t ↦ {ω : Ω | path X ω ∈ retAt t ∧ sh t (path X ω) ∈ {y' | pos y' (n - t) = 0}}) := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro ω ⟨h1, _⟩ ⟨h2, _⟩
    exact (retAt_disjoint hne).notMem_of_mem_left h1 h2
  have hmeas : ∀ t ∈ Finset.range (n + 1),
      MeasurableSet {ω : Ω | path X ω ∈ retAt t ∧ sh t (path X ω) ∈ {y' | pos y' (n - t) = 0}} :=
    fun t _ ↦ meas_block hX (det_retAt t) (det_pos (n - t) 0)
  have hm : ℙ {ω : Ω | pos (path X ω) n = 0} =
      ∑ t ∈ Finset.range (n + 1),
        ℙ {ω : Ω | path X ω ∈ retAt t ∧ sh t (path X ω) ∈ {y' | pos y' (n - t) = 0}} := by
    rw [hset, measure_biUnion_finset hdisj hmeas]
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ℙ _)] at hr
  refine hr.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
  rw [prob_block hX (det_retAt t) (det_pos (n - t) 0), ENNReal.toReal_mul]
  rfl

lemma qHit_succ_eq_sum {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {m : ℕ} (hm : 1 ≤ m)
    (z : ℤ × ℤ) (n : ℕ) :
    qHit X (m + 1) z n = ∑ t ∈ Finset.range (n + 1), qHit X m z t * qRet X (n - t) := by
  have hset : {ω : Ω | path X ω ∈ hitAt (m + 1) z n} =
      ⋃ t ∈ Finset.range (n + 1),
        {ω | path X ω ∈ hitAt m z t ∧ sh t (path X ω) ∈ retAt (n - t)} := by
    ext ω
    have := congrArg (path X ω ∈ ·) (hitAt_succ_eq_biUnion hm z n)
    simpa [Set.mem_iUnion] using this
  have hdisj : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ)
      (fun t ↦ {ω : Ω | path X ω ∈ hitAt m z t ∧ sh t (path X ω) ∈ retAt (n - t)}) := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro ω ⟨h1, _⟩ ⟨h2, _⟩
    exact (hitAt_disjoint hm z hne).notMem_of_mem_left h1 h2
  have hmeas : ∀ t ∈ Finset.range (n + 1),
      MeasurableSet {ω : Ω | path X ω ∈ hitAt m z t ∧ sh t (path X ω) ∈ retAt (n - t)} :=
    fun t _ ↦ meas_block hX (det_hitAt m z t) (det_retAt (n - t))
  have hm_eq : ℙ {ω : Ω | path X ω ∈ hitAt (m + 1) z n} =
      ∑ t ∈ Finset.range (n + 1),
        ℙ {ω : Ω | path X ω ∈ hitAt m z t ∧ sh t (path X ω) ∈ retAt (n - t)} := by
    rw [hset, measure_biUnion_finset hdisj hmeas]
  have hr := congrArg ENNReal.toReal hm_eq
  rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ℙ _)] at hr
  refine hr.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
  rw [prob_block hX (det_hitAt m z t) (det_retAt (n - t)), ENNReal.toReal_mul]
  rfl

noncomputable def genHit {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ)
    (s : ℝ) (m : ℕ) (z : ℤ × ℤ) : ℝ :=
  ∑' t : ℕ, s ^ t * qHit X m z t

noncomputable def genRet {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (s : ℝ) : ℝ :=
  ∑' t : ℕ, s ^ t * qRet X t

lemma summable_genHit {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {m : ℕ} (hm : 1 ≤ m) (z : ℤ × ℤ) :
    Summable (fun t : ℕ ↦ s ^ t * qHit X m z t) :=
  Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hs0 t) (qHit_nonneg X m z t))
    (fun t ↦ mul_le_of_le_one_right (pow_nonneg hs0 t)
      ((summable_qHit hX hm z).le_tsum t (fun k _ ↦ qHit_nonneg X m z k) |>.trans
        (tsum_qHit_le_one hX hm z)))
    (summable_geometric_of_lt_one hs0 hs1)

lemma summable_genRet {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Summable (fun t : ℕ ↦ s ^ t * qRet X t) :=
  Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hs0 t) (qRet_nonneg X t))
    (fun t ↦ mul_le_of_le_one_right (pow_nonneg hs0 t)
      (((summable_qRet hX).le_tsum t (fun k _ ↦ qRet_nonneg X k)).trans
        (Real.tsum_le_of_sum_range_le (fun k ↦ qRet_nonneg X k) (sum_qRet_le_one hX))))
    (summable_geometric_of_lt_one hs0 hs1)

lemma green_eq_genHit_mul_green_zero {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (z : ℤ × ℤ) :
    green X s z = genHit X s 1 z * green X s 0 := by
  have h1 := summable_genHit hX hs0 hs1 le_rfl z
  have h2 := summable_green X hs0 hs1 0
  have hn1 : Summable (fun t ↦ ‖s ^ t * qHit X 1 z t‖) :=
    h1.congr fun t ↦ (Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs0 _) (qHit_nonneg X 1 z _))).symm
  have hn2 : Summable (fun t ↦ ‖s ^ t * p X 0 t‖) :=
    h2.congr fun t ↦ (Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs0 _) (p_nonneg X 0 _))).symm
  have hc := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hn1 hn2
  symm
  refine hc.trans (tsum_congr fun n ↦ ?_)
  rw [p_eq_sum_hitAt_one hX z n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_range] at ht
  rw [show (s ^ t * qHit X 1 z t) * (s ^ (n - t) * p X 0 (n - t)) =
    (s ^ t * s ^ (n - t)) * (qHit X 1 z t * p X 0 (n - t)) by ring,
    ← pow_add, show t + (n - t) = n by omega]

lemma green_zero_eq_one_add_genRet_mul {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    green X s 0 = 1 + genRet X s * green X s 0 := by
  have h1 := summable_genRet hX hs0 hs1
  have h2 := summable_green X hs0 hs1 0
  have hn1 : Summable (fun t ↦ ‖s ^ t * qRet X t‖) :=
    h1.congr fun t ↦ (Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs0 _) (qRet_nonneg X _))).symm
  have hn2 : Summable (fun t ↦ ‖s ^ t * p X 0 t‖) :=
    h2.congr fun t ↦ (Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs0 _) (p_nonneg X 0 _))).symm
  have hc := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hn1 hn2
  have hsum_ret : (∑' n : ℕ, ∑ t ∈ Finset.range (n + 1),
      (s ^ t * qRet X t) * (s ^ (n - t) * p X 0 (n - t))) =
      ∑' n : ℕ, (if n = 0 then (0 : ℝ) else s ^ n * p X 0 n) := by
    refine tsum_congr fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [qRet_zero]
    · rw [if_neg hn.ne', p_zero_eq_sum_retAt hX hn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      rw [show (s ^ t * qRet X t) * (s ^ (n - t) * p X 0 (n - t)) =
        (s ^ t * s ^ (n - t)) * (qRet X t * p X 0 (n - t)) by ring,
        ← pow_add, show t + (n - t) = n by omega]
  have hgr : green X s 0 = 1 + ∑' n : ℕ, (if n = 0 then (0 : ℝ) else s ^ n * p X 0 n) := by
    have hs_gr := (summable_green X hs0 hs1 0).tsum_eq_zero_add
    unfold green at hs_gr ⊢
    rw [hs_gr]
    simp only [pow_zero, one_mul, p_zero_at hX, ↓reduceIte]
    congr 1
    have hsum_ite : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else s ^ n * p X 0 n) :=
      (summable_nat_add_iff 1).mp (((summable_nat_add_iff 1).mpr (summable_green X hs0 hs1 0)).congr
        fun n ↦ by simp)
    rw [hsum_ite.tsum_eq_zero_add, if_pos rfl, zero_add]
    exact tsum_congr fun n ↦ by simp
  conv_lhs => rw [hgr, ← hsum_ret, ← hc]
  rfl

lemma genHit_succ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {m : ℕ} (hm : 1 ≤ m) (z : ℤ × ℤ) :
    genHit X s (m + 1) z = genHit X s m z * genRet X s := by
  have h1 := summable_genHit hX hs0 hs1 hm z
  have h2 := summable_genRet hX hs0 hs1
  have hn1 : Summable (fun t ↦ ‖s ^ t * qHit X m z t‖) :=
    h1.congr fun t ↦ (Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs0 _) (qHit_nonneg X m z _))).symm
  have hn2 : Summable (fun t ↦ ‖s ^ t * qRet X t‖) :=
    h2.congr fun t ↦ (Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs0 _) (qRet_nonneg X _))).symm
  have hc := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hn1 hn2
  symm
  refine hc.trans (tsum_congr fun n ↦ ?_)
  rw [qHit_succ_eq_sum hX hm z n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_range] at ht
  rw [show (s ^ t * qHit X m z t) * (s ^ (n - t) * qRet X (n - t)) =
    (s ^ t * s ^ (n - t)) * (qHit X m z t * qRet X (n - t)) by ring,
    ← pow_add, show t + (n - t) = n by omega]

lemma one_le_green_zero {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    1 ≤ green X s 0 := by
  have hs_gr := (summable_green X hs0 hs1 0).tsum_eq_zero_add
  unfold green
  rw [hs_gr]
  simp only [pow_zero, one_mul, p_zero_at hX, ↓reduceIte]
  exact le_add_of_nonneg_right (tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg hs0 _) (p_nonneg X 0 _))

lemma genHit_eq {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {m : ℕ} (hm : 1 ≤ m) (z : ℤ × ℤ) :
    genHit X s m z = (green X s z / green X s 0) * (1 - 1 / green X s 0) ^ (m - 1) := by
  have hg0 : 0 < green X s 0 := lt_of_lt_of_le zero_lt_one (one_le_green_zero hX hs0 hs1)
  have h1 : genHit X s 1 z = green X s z / green X s 0 := by
    rw [eq_div_iff hg0.ne', green_eq_genHit_mul_green_zero hX hs0 hs1 z]
  have hret : genRet X s = 1 - 1 / green X s 0 := by
    have h0 := green_zero_eq_one_add_genRet_mul hX hs0 hs1
    field_simp [hg0.ne']
    linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, genHit_succ hX hs0 hs1 hk1 z, ih hk1, hret]
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    ring

lemma prob_locShift_ge_of_genHit {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {m : ℕ} (hm : 1 ≤ m) (z : ℤ × ℤ) (M : ℕ) :
    (green X s z / green X s 0) * (1 - 1 / green X s 0) ^ (m - 1) - s ^ (M + 1) ≤
      (ℙ {ω | m ≤ locShift 0 (path X ω) M z}).toReal := by
  rw [← genHit_eq hX hs0 hs1 hm z]
  have hsub : (⋃ t ∈ Finset.range (M + 1), {ω : Ω | path X ω ∈ hitAt m z t}) ⊆
      {ω : Ω | m ≤ locShift 0 (path X ω) M z} := by
    intro ω hω
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hω
    obtain ⟨t, ht, hmem⟩ := hω
    exact hitAt_subset_locShift z (by omega) hmem
  have hdisj : Set.PairwiseDisjoint (Finset.range (M + 1) : Set ℕ)
      fun t ↦ {ω : Ω | path X ω ∈ hitAt m z t} := fun t₁ _ t₂ _ hne ↦
    (hitAt_disjoint hm z hne).preimage (path X)
  have hmeas : ∀ t ∈ Finset.range (M + 1), MeasurableSet {ω : Ω | path X ω ∈ hitAt m z t} :=
    fun t _ ↦ by rw [path_eq]; exact det_meas hX (det_hitAt m z t) 0
  have hm_le : (∑ t ∈ Finset.range (M + 1), ℙ {ω | path X ω ∈ hitAt m z t}) ≤
      ℙ {ω | m ≤ locShift 0 (path X ω) M z} := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact measure_mono hsub
  have hr_le : ∑ t ∈ Finset.range (M + 1), qHit X m z t ≤
      (ℙ {ω | m ≤ locShift 0 (path X ω) M z}).toReal := by
    have h1 := ENNReal.toReal_mono (measure_ne_top ℙ _) hm_le
    rwa [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ℙ _)] at h1
  have hpref : ∑ t ∈ Finset.range (M + 1), s ^ t * qHit X m z t ≤
      ∑ t ∈ Finset.range (M + 1), qHit X m z t := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    exact mul_le_of_le_one_left (qHit_nonneg X m z t) (pow_le_one₀ hs0 hs1.le)
  have htail_le : ∑' k : ℕ, s ^ (k + (M + 1)) * qHit X m z (k + (M + 1)) ≤ s ^ (M + 1) := by
    have hs_tail : Summable (fun k : ℕ ↦ s ^ (M + 1) * qHit X m z (k + (M + 1))) :=
      ((summable_nat_add_iff (M + 1)).mpr (summable_qHit hX hm z)).mul_left _
    have hterm : ∀ k : ℕ,
        s ^ (k + (M + 1)) * qHit X m z (k + (M + 1)) ≤
          s ^ (M + 1) * qHit X m z (k + (M + 1)) := by
      intro k
      refine mul_le_mul_of_nonneg_right ?_ (qHit_nonneg X m z _)
      rw [add_comm, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hs0 _) (pow_le_one₀ hs0 hs1.le)
    have hle1 := ((summable_nat_add_iff (M + 1)).mpr (summable_genHit hX hs0 hs1 hm z)).tsum_le_tsum
      hterm hs_tail
    rw [tsum_mul_left] at hle1
    have hle2 : ∑' k : ℕ, qHit X m z (k + (M + 1)) ≤ 1 := by
      have hsp := (summable_qHit hX hm z).sum_add_tsum_nat_add (M + 1)
      have hp0 : 0 ≤ ∑ t ∈ Finset.range (M + 1), qHit X m z t :=
        Finset.sum_nonneg fun t _ ↦ qHit_nonneg X m z t
      linarith [tsum_qHit_le_one hX hm z]
    calc ∑' k : ℕ, s ^ (k + (M + 1)) * qHit X m z (k + (M + 1))
        ≤ s ^ (M + 1) * ∑' k : ℕ, qHit X m z (k + (M + 1)) := hle1
      _ ≤ s ^ (M + 1) * 1 := mul_le_mul_of_nonneg_left hle2 (pow_nonneg hs0 _)
      _ = s ^ (M + 1) := mul_one _
  have hsp := (summable_genHit hX hs0 hs1 hm z).sum_add_tsum_nat_add (M + 1)
  unfold genHit
  linarith

/- ### Section 5: Geometric Perimeter Estimates and Super-Solution Chernoff Bounds -/

end OMA.H2DPRZ

/-!
# Erdős–Taylor, upper half

For the planar simple random walk, `limsup_x P(L_{⌊e^x⌋} ≥ a x) ≤ e^{-π a}`, where `L_N` is the
number of visits to the origin up to time `N`. Proof: for `0 < s < 1`, the generating function
of the time of the `m`-th visit to `0` is `(1 - 1/G_s(0))^{m-1}`, so
`s^N P(L_N ≥ m) ≤ (1 - 1/G_s(0))^{m-1} ≤ exp(-(m-1)/G_s(0))`. Take `s = 1 - 1/(K N)`: Bernoulli
gives `s^N ≥ 1 - 1/K`, and `G_s(0) ≤ log (K N) / π + 2`. With `m = ⌈a x⌉` and `N = ⌊e^x⌋` the
bound tends to `e^{-π a} K/(K-1)`.
-/

namespace OMA.ET

open MeasureTheory ProbabilityTheory Filter Erdos1165 OMA.H2DPRZ
open scoped ENNReal Topology Real

/-- At least `m ≥ 1` visits to `z` by time `N` means the `m`-th visit happened at a time `≤ N`. -/
lemma exists_hitAt {y : ℕ → ℤ × ℤ} {z : ℤ × ℤ} {m : ℕ} (hm : 1 ≤ m) :
    ∀ N : ℕ, m ≤ locShift 0 y N z → ∃ t ≤ N, y ∈ hitAt m z t := by
  intro N
  induction N with
  | zero =>
    intro h
    rw [locShift_zero_zero] at h
    split_ifs at h with hz
    · refine ⟨0, le_rfl, ?_, ?_⟩
      · rw [pos_zero, hz]
      · rw [locShift_zero_zero, if_pos hz]; omega
    · omega
  | succ N ih =>
    intro h
    by_cases hN : m ≤ locShift 0 y N z
    · obtain ⟨t, ht, hy⟩ := ih hN
      exact ⟨t, by omega, hy⟩
    · rw [locShift_zero_succ] at h
      split_ifs at h with hp
      · refine ⟨N + 1, le_rfl, hp, ?_⟩
        rw [locShift_zero_succ, if_pos hp]; omega
      · omega

/-- `s^N P(L_N ≥ m) ≤ (1 - 1/G_s(0))^{m-1}`. -/
lemma pow_mul_prob_le {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    s ^ N * (ℙ {ω | m ≤ locShift 0 (path X ω) N 0}).toReal ≤
      (1 - 1 / green X s 0) ^ (m - 1) := by
  have hsub : {ω : Ω | m ≤ locShift 0 (path X ω) N 0} ⊆
      ⋃ t ∈ Finset.range (N + 1), {ω : Ω | path X ω ∈ hitAt m 0 t} := by
    intro ω hω
    obtain ⟨t, htN, ht⟩ := exists_hitAt hm N hω
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
    exact ⟨t, by omega, ht⟩
  have h1 : (ℙ {ω | m ≤ locShift 0 (path X ω) N 0}).toReal ≤
      ∑ t ∈ Finset.range (N + 1), qHit X m 0 t := by
    have hle := (measure_mono hsub).trans
      (measure_biUnion_finset_le (μ := (ℙ : Measure Ω)) (Finset.range (N + 1))
        (fun t ↦ {ω : Ω | path X ω ∈ hitAt m 0 t}))
    have hfin : (∑ t ∈ Finset.range (N + 1), (ℙ : Measure Ω) {ω : Ω | path X ω ∈ hitAt m 0 t}) ≠ ∞ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _
    calc (ℙ {ω | m ≤ locShift 0 (path X ω) N 0}).toReal
        ≤ (∑ t ∈ Finset.range (N + 1), (ℙ : Measure Ω) {ω : Ω | path X ω ∈ hitAt m 0 t}).toReal :=
          ENNReal.toReal_mono hfin hle
      _ = ∑ t ∈ Finset.range (N + 1), qHit X m 0 t := by
          rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
          rfl
  have h2 : s ^ N * ∑ t ∈ Finset.range (N + 1), qHit X m 0 t ≤
      ∑ t ∈ Finset.range (N + 1), s ^ t * qHit X m 0 t := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    have htN : t ≤ N := by rw [Finset.mem_range] at ht; omega
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs0.le hs1.le htN) (qHit_nonneg X m 0 t)
  have h3 : ∑ t ∈ Finset.range (N + 1), s ^ t * qHit X m 0 t ≤ genHit X s m 0 :=
    (summable_genHit hX hs0.le hs1 hm 0).sum_le_tsum _
      (fun t _ ↦ mul_nonneg (pow_nonneg hs0.le t) (qHit_nonneg X m 0 t))
  have hG : 0 < green X s 0 := lt_of_lt_of_le zero_lt_one (one_le_green_zero hX hs0.le hs1)
  have h4 : genHit X s m 0 = (1 - 1 / green X s 0) ^ (m - 1) := by
    rw [genHit_eq hX hs0.le hs1 hm 0, div_self hG.ne', one_mul]
  calc s ^ N * (ℙ {ω | m ≤ locShift 0 (path X ω) N 0}).toReal
      ≤ s ^ N * ∑ t ∈ Finset.range (N + 1), qHit X m 0 t :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hs0.le N)
    _ ≤ (1 - 1 / green X s 0) ^ (m - 1) := h2.trans (h3.trans h4.le)

/-- The ratio in the exponent: `(a x - 1) / ((x + ℓ)/π + 2) → π a`. -/
lemma tendsto_ratio (a ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    Tendsto (fun x : ℝ ↦ (a * x - 1) / ((x + ℓ) / Real.pi + 2)) atTop (𝓝 (Real.pi * a)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hnum : Tendsto (fun x : ℝ ↦ a - x⁻¹) atTop (𝓝 (a - 0)) := tendsto_const_nhds.sub hinv
  have hden : Tendsto (fun x : ℝ ↦ 1 / Real.pi + (ℓ / Real.pi + 2) * x⁻¹) atTop
      (𝓝 (1 / Real.pi + (ℓ / Real.pi + 2) * 0)) := tendsto_const_nhds.add (hinv.const_mul _)
  have hlim := hnum.div hden (by simp [hpi.ne'])
  have e : (a - 0) / (1 / Real.pi + (ℓ / Real.pi + 2) * 0) = Real.pi * a := by
    rw [sub_zero, mul_zero, add_zero, div_div_eq_mul_div, div_one, mul_comm]
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hd1 : 0 < 1 / Real.pi + (ℓ / Real.pi + 2) * x⁻¹ := by positivity
  have hd2 : 0 < (x + ℓ) / Real.pi + 2 := by positivity
  show (a - x⁻¹) / (1 / Real.pi + (ℓ / Real.pi + 2) * x⁻¹) = (a * x - 1) / ((x + ℓ) / Real.pi + 2)
  rw [div_eq_div_iff hd1.ne' hd2.ne']
  field_simp
  ring

end OMA.ET

open MeasureTheory ProbabilityTheory Filter Erdos1165 OMA.H2DPRZ OMA.ET
open scoped ENNReal Topology Real

theorem OMA.solution : OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R1_H2_R1.H2 := by
  intro a ha ε hε
  haveI := OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R1_H2_R1.isProbabilityMeasure_step
  letI : MeasureSpace (ℕ → ℤ × ℤ) :=
    ⟨Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count Erdos1165.steps)⟩
  haveI hPr : IsProbabilityMeasure (ℙ : Measure (ℕ → ℤ × ℤ)) := by
    change IsProbabilityMeasure
      (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count Erdos1165.steps))
    infer_instance
  set X : ℕ → (ℕ → ℤ × ℤ) → ℤ × ℤ := fun k s => s k
  have hX : IsSimpleRandomWalkSteps X := by
    refine ⟨fun k ↦ measurable_pi_apply k, ?_, fun k ↦ ?_⟩
    · exact iIndepFun_infinitePi (X := fun _ (z : ℤ × ℤ) ↦ z) (fun _ ↦ measurable_id)
    · exact Measure.infinitePi_map_eval _ k
  have hpi : 0 < Real.pi := Real.pi_pos
  -- the constant K, with 1/(K-1) < ε/2
  set K : ℕ := ⌈2 / ε⌉₊ + 2
  have hK2 : (2 : ℝ) ≤ K := by simp only [K]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈2 / ε⌉₊]
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hKε : 1 / ((K : ℝ) - 1) < ε / 2 := by
    have hc : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have : (K : ℝ) - 1 = ⌈2 / ε⌉₊ + 1 := by simp only [K]; push_cast; ring
    rw [this, div_lt_iff₀ (by positivity)]
    have : ε / 2 * (2 / ε) = 1 := by field_simp
    nlinarith
  set ℓ : ℝ := Real.log K
  set C : ℝ := (K : ℝ) / ((K : ℝ) - 1)
  have hC : C * Real.exp (-Real.pi * a) < Real.exp (-Real.pi * a) + ε := by
    have e : C = 1 + 1 / ((K : ℝ) - 1) := by simp only [C]; field_simp; ring
    have h1 : Real.exp (-Real.pi * a) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    have h0 : 0 < Real.exp (-Real.pi * a) := Real.exp_pos _
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt (one_div_pos.mpr hK1))]
  -- the bound function and its limit
  have hf : Tendsto (fun x : ℝ ↦ C * Real.exp (-((a * x - 1) / ((x + ℓ) / Real.pi + 2)))) atTop
      (𝓝 (C * Real.exp (-Real.pi * a))) := by
    have := ((tendsto_ratio a ℓ (Real.log_nonneg (by linarith))).neg).rexp.const_mul C
    simpa [neg_mul] using this
  have hev := hf.eventually (gt_mem_nhds hC)
  filter_upwards [hev, eventually_ge_atTop (1 / a), eventually_ge_atTop (0 : ℝ)] with x hx hxa hx0
  -- notation at time scale x
  set N : ℕ := ⌊Real.exp x⌋₊
  have hN1 : 1 ≤ N := Nat.one_le_floor_iff _ |>.mpr (Real.one_le_exp hx0)
  have hNx : (N : ℝ) ≤ Real.exp x := Nat.floor_le (Real.exp_pos x).le
  set M : ℕ := K * N
  have hM2 : 2 ≤ M := by
    have : 2 ≤ K := by exact_mod_cast hK2
    simp only [M]; nlinarith
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  set s : ℝ := 1 - 1 / (M : ℝ)
  have hs1 : s < 1 := by simp only [s]; linarith [one_div_pos.mpr hMpos]
  have hs0 : 0 < s := by
    simp only [s]
    have : 1 / (M : ℝ) < 1 := by rw [div_lt_one hMpos]; exact_mod_cast (by omega : 1 < M)
    linarith
  -- s^N ≥ 1 - 1/K
  have hsN : 1 - 1 / (K : ℝ) ≤ s ^ N := by
    have hb := one_add_mul_le_pow (a := -(1 / (M : ℝ))) (by
      have : 1 / (M : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ M)) hMpos.le
      linarith) N
    have e : 1 + (N : ℝ) * -(1 / (M : ℝ)) = 1 - 1 / (K : ℝ) := by
      simp only [M]; push_cast
      have : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have hK0 : (K : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [e] at hb
    simpa [s, sub_eq_add_neg] using hb
  have hsNpos : 0 < 1 - 1 / (K : ℝ) := by
    have : 1 / (K : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  -- Green function bounds
  have hG1 : 1 ≤ green X s 0 := one_le_green_zero hX hs0.le hs1
  have hGU : green X s 0 ≤ (x + ℓ) / Real.pi + 2 := by
    have h := green_zero_le hX hM2
    have hlog : Real.log M ≤ x + ℓ := by
      have : (M : ℝ) = K * N := by simp only [M]; push_cast; ring
      rw [this, Real.log_mul (by linarith) (by exact_mod_cast (by omega : N ≠ 0))]
      have : Real.log N ≤ x := by
        calc Real.log N ≤ Real.log (Real.exp x) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hNx
          _ = x := Real.log_exp x
      simp only [ℓ]; linarith
    calc green X s 0 ≤ Real.log M / Real.pi + 2 := h
      _ ≤ (x + ℓ) / Real.pi + 2 := by gcongr
  -- the event in terms of locShift
  set m : ℕ := ⌈a * x⌉₊
  have hax : 1 ≤ a * x := by
    have := mul_le_mul_of_nonneg_left hxa ha.le
    rwa [mul_one_div_cancel ha.ne'] at this
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := hax.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hevent : {ω : ℕ → ℤ × ℤ | a * x ≤ (Erdos1165.localTime (fun k (s : ℕ → ℤ × ℤ) => s k)
      ⌊Real.exp x⌋₊ ω (0, 0) : ℝ)} = {ω | m ≤ locShift 0 (path X ω) N 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hloc : Erdos1165.localTime (fun k (s : ℕ → ℤ × ℤ) => s k) ⌊Real.exp x⌋₊ ω (0, 0) =
        locShift 0 (path X ω) N 0 := by
      simp only [Erdos1165.localTime, locShift, Erdos1165.position, pos, path, X, N, zero_add]
      rfl
    rw [hloc, Nat.ceil_le]
  -- the bound
  have hP := pow_mul_prob_le hX hs0 hs1 hm1 N
  set P : ℝ := (ℙ {ω : ℕ → ℤ × ℤ | m ≤ locShift 0 (path X ω) N 0}).toReal
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hpow : (1 - 1 / green X s 0) ^ (m - 1) ≤
      Real.exp (-((a * x - 1) / ((x + ℓ) / Real.pi + 2))) := by
    have hG0 : 0 < green X s 0 := by linarith
    have hb0 : 0 ≤ 1 - 1 / green X s 0 := by
      rw [sub_nonneg, div_le_one hG0]; exact hG1
    calc (1 - 1 / green X s 0) ^ (m - 1) ≤ (Real.exp (-(1 / green X s 0))) ^ (m - 1) :=
          pow_le_pow_left₀ hb0 (by linarith [Real.add_one_le_exp (-(1 / green X s 0))]) _
      _ = Real.exp (-(((m - 1 : ℕ) : ℝ) / green X s 0)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-((a * x - 1) / ((x + ℓ) / Real.pi + 2))) := by
          apply Real.exp_le_exp.mpr
          rw [neg_le_neg_iff]
          have hm' : a * x - 1 ≤ ((m - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hm1]; push_cast
            linarith [Nat.le_ceil (a * x)]
          have hnum0 : 0 ≤ a * x - 1 := by linarith
          calc (a * x - 1) / ((x + ℓ) / Real.pi + 2) ≤ (a * x - 1) / green X s 0 :=
                div_le_div_of_nonneg_left hnum0 hG0 hGU
            _ ≤ ((m - 1 : ℕ) : ℝ) / green X s 0 := div_le_div_of_nonneg_right hm' hG0.le
  have hfinal : P ≤ C * Real.exp (-((a * x - 1) / ((x + ℓ) / Real.pi + 2))) := by
    have h1 : (1 - 1 / (K : ℝ)) * P ≤ Real.exp (-((a * x - 1) / ((x + ℓ) / Real.pi + 2))) :=
      (mul_le_mul_of_nonneg_right hsN hP0).trans (hP.trans hpow)
    have eC : C = 1 / (1 - 1 / (K : ℝ)) := by
      simp only [C]; field_simp
    rw [eC, one_div_mul_eq_div, le_div_iff₀ hsNpos]
    linarith
  rw [hevent]
  exact (hfinal.trans hx.le)
