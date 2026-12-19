import Mathlib

set_option autoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HochbergCarry

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/- The full-level branch takes priority. For α ≥ 0 a tie below the half-level
   threshold always falls in that branch. A separate test flag handles α = 0. -/
def rejH1 (α p1 p2 : ℝ) : Prop :=
  max p1 p2 ≤ α ∨ (p1 < p2 ∧ p1 ≤ α / 2)

def rejH2 (α p1 p2 : ℝ) : Prop :=
  max p1 p2 ≤ α ∨ (p2 < p1 ∧ p2 ≤ α / 2)

def tested (α p1 p2 : ℝ) : Prop :=
  max p1 p2 ≤ α ∨ min p1 p2 ≤ α / 2

def carry (α p1 p2 : ℝ) : ℝ :=
  if max p1 p2 ≤ α then α else if min p1 p2 ≤ α / 2 then α / 2 else 0

def rejH3 (α p1 p2 p3 : ℝ) : Prop :=
  tested α p1 p2 ∧ p3 ≤ carry α p1 p2

/-- R1 keeps both primary rules and opens the secondary test only on joint rejection. -/
def rejH3_R1 (α p1 p2 p3 : ℝ) : Prop :=
  (rejH1 α p1 p2 ∧ rejH2 α p1 p2) ∧ p3 ≤ α

def rejH1_R2 (α p1 : ℝ) : Prop := p1 ≤ α / 2

def rejH2_R2 (α p2 : ℝ) : Prop := p2 ≤ α / 2

def carry_R2 (α p1 p2 : ℝ) : ℝ :=
  α / 2 * ((if p1 ≤ α / 2 then 1 else 0) + (if p2 ≤ α / 2 then 1 else 0))

def rejH3_R2 (α p1 p2 p3 : ℝ) : Prop :=
  (rejH1_R2 α p1 ∨ rejH2_R2 α p2) ∧ p3 ≤ carry_R2 α p1 p2

theorem fwe_iff {α p1 p2 p3 : ℝ} (hα : 0 ≤ α) (h2 : p2 ≤ α / 2) :
    (rejH1 α p1 p2 ∨ rejH3 α p1 p2 p3) ↔ (p1 ≤ α ∨ p3 ≤ α / 2) := by
  have h2' : p2 ≤ α := by linarith
  by_cases h1 : p1 ≤ α
  · exact iff_of_true (.inl (.inl (max_le h1 h2'))) (.inl h1)
  · have hmax : ¬max p1 p2 ≤ α := fun h => h1 ((le_max_left _ _).trans h)
    have hmin : min p1 p2 ≤ α / 2 := (min_le_right _ _).trans h2
    have hn : ¬p1 < p2 := fun h => h1 (h.le.trans h2')
    simp [rejH1, rejH3, tested, carry, hmax, hmin, hn, h1]

theorem fwe_iff_R1 {α p1 p2 p3 : ℝ} (h2 : p2 ≤ α) :
    (rejH1 α p1 p2 ∨ rejH3_R1 α p1 p2 p3) ↔ p1 ≤ α := by
  constructor
  · intro he
    have h : rejH1 α p1 p2 := he.elim id (fun h => h.1.1)
    exact h.elim (fun hm => (le_max_left _ _).trans hm) (fun hs => hs.1.le.trans h2)
  · exact fun h => .inl (.inl (max_le h h2))

theorem fwe_iff_R2 {α p1 p2 p3 : ℝ} (h2 : p2 ≤ α / 2) :
    (rejH1_R2 α p1 ∨ rejH3_R2 α p1 p2 p3) ↔ (p1 ≤ α / 2 ∨ p3 ≤ α / 2) := by
  by_cases h1 : p1 ≤ α / 2
  · exact iff_of_true (.inl h1) (.inl h1)
  · simp [rejH3_R2, rejH1_R2, rejH2_R2, carry_R2, h1, h2]

/-- Partition at the first cutoff, counting its boundary only in the left strip. -/
theorem volume_strips {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    volume {q : ℝ × ℝ | q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      (q.1 ≤ a ∨ q.2 ≤ b)} = ENNReal.ofReal (a + (1 - a) * b) := by
  have partition : {q : ℝ × ℝ | q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      (q.1 ≤ a ∨ q.2 ≤ b)} =
      (Icc 0 a ×ˢ Icc 0 1) ∪ (Ioc a 1 ×ˢ Icc 0 b) := by
    ext q
    simp only [mem_ofPred_eq, mem_prod, mem_Icc, mem_union, mem_Ioc]
    constructor
    · rintro ⟨⟨hx, hy⟩, h⟩
      rcases le_or_gt q.1 a with hxa | hax
      · exact .inl ⟨⟨hx.1, hxa⟩, hy⟩
      · exact .inr ⟨⟨hax, hx.2⟩, hy.1, h.resolve_left (not_le.mpr hax)⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨⟨⟨hx.1, hx.2.trans ha'⟩, hy⟩, .inl hx.2⟩
      · exact ⟨⟨⟨ha.trans hx.1.le, hx.2⟩, hy.1, hy.2.trans hb'⟩, .inr hy.2⟩
  have hd : Disjoint (Icc 0 a ×ˢ Icc (0 : ℝ) 1) (Ioc a 1 ×ˢ Icc 0 b) :=
    disjoint_left.mpr fun _ hl hr => (not_lt.mpr hl.1.2) hr.1.1
  rw [partition, measure_union hd (measurableSet_Ioc.prod measurableSet_Icc),
    Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, Real.volume_Icc,
    Real.volume_Icc, Real.volume_Ioc, Real.volume_Icc, ENNReal.ofReal_add ha
      (mul_nonneg (sub_nonneg.mpr ha') hb), ENNReal.ofReal_mul (sub_nonneg.mpr ha')]
  simp

theorem volume_fwe {α : ℝ} (hα : 0 ≤ α) (h1 : α ≤ 1) :
    volume {q : ℝ × ℝ | q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      (q.1 ≤ α ∨ q.2 ≤ α / 2)} = ENNReal.ofReal (α + (1 - α) * (α / 2)) := by
  exact volume_strips hα h1 (by positivity) (by linarith)

theorem volume_fwe_twentieth :
    volume {q : ℝ × ℝ | q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      (q.1 ≤ 1 / 20 ∨ q.2 ≤ (1 / 20) / 2)} = ENNReal.ofReal (59 / 800) := by
  rw [volume_fwe (by norm_num) (by norm_num)]
  congr 1
  norm_num

theorem inflation_twentieth : (1 / 20 : ℝ) < 59 / 800 := by norm_num

theorem inflation {α : ℝ} (hα : 0 < α) (h1 : α < 1) :
    α < α + (1 - α) * (α / 2) := by
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr h1) (half_pos hα))

theorem volume_fwe_R1 {α : ℝ} (h1 : α ≤ 1) :
    volume {q : ℝ × ℝ | q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      q.1 ≤ α} = ENNReal.ofReal α := by
  have region : {q : ℝ × ℝ | q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      q.1 ≤ α} = Icc 0 α ×ˢ Icc 0 1 := by
    ext q
    exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1, h.1.2.trans h1⟩, h.2⟩, h.1.2⟩⟩
  rw [region, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  simp

theorem volume_fwe_R2 {α : ℝ} (hα : 0 ≤ α) (h1 : α ≤ 1) :
    volume {q : ℝ × ℝ | q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      (q.1 ≤ α / 2 ∨ q.2 ≤ α / 2)} = ENNReal.ofReal (α - α ^ 2 / 4) := by
  have h : 0 ≤ α / 2 := by positivity
  have h' : α / 2 ≤ 1 := by linarith
  rw [volume_strips h h' h h']
  congr 1
  ring

theorem bound_R2 (α : ℝ) : α - α ^ 2 / 4 ≤ α := by
  exact sub_le_self _ (by positivity)

theorem measure_fwe {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {P1 P3 : Ω → ℝ} (h1 : Measurable P1) (h3 : Measurable P3) (α : ℝ) :
    μ {ω | P1 ω ≤ α ∨ P3 ω ≤ α / 2} =
      μ {ω | P1 ω ≤ α} + μ {ω | α < P1 ω ∧ P3 ω ≤ α / 2} := by
  have partition : {ω | P1 ω ≤ α ∨ P3 ω ≤ α / 2} =
      {ω | P1 ω ≤ α} ∪ {ω | α < P1 ω ∧ P3 ω ≤ α / 2} := by
    ext ω
    by_cases h : P1 ω ≤ α
    · simp [h]
    · simp [h, lt_of_not_ge h]
  rw [partition]
  exact measure_union (disjoint_left.mpr fun _ hl hr => (not_lt.mpr hl) hr.1)
    ((measurableSet_lt measurable_const h1).inter (measurableSet_le h3 measurable_const))

theorem measure_fwe_gt_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {P1 P3 : Ω → ℝ} (h1 : Measurable P1) (h3 : Measurable P3) (α : ℝ) :
    μ {ω | P1 ω ≤ α} < μ {ω | P1 ω ≤ α ∨ P3 ω ≤ α / 2} ↔
      μ {ω | P1 ω ≤ α} ≠ ∞ ∧ 0 < μ {ω | α < P1 ω ∧ P3 ω ≤ α / 2} := by
  rw [measure_fwe μ h1 h3 α]
  constructor
  · intro h
    refine ⟨ne_top_of_lt h, pos_iff_ne_zero.mpr ?_⟩
    intro hz
    rw [hz, add_zero] at h
    exact lt_irrefl _ h
  · exact fun h => ENNReal.lt_add_right h.1 h.2.ne'

theorem prob_fwe_gt_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P1 P3 : Ω → ℝ} (h1 : Measurable P1) (h3 : Measurable P3) (α : ℝ) :
    μ {ω | P1 ω ≤ α} < μ {ω | P1 ω ≤ α ∨ P3 ω ≤ α / 2} ↔
      0 < μ {ω | α < P1 ω ∧ P3 ω ≤ α / 2} := by
  rw [measure_fwe_gt_iff μ h1 h3 α, and_iff_right (measure_ne_top μ _)]

theorem measure_fwe_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P1 P3 : Ω → ℝ) (α : ℝ) :
    μ {ω | P1 ω ≤ α ∨ P3 ω ≤ α / 2} ≤ μ {ω | P1 ω ≤ α} + μ {ω | P3 ω ≤ α / 2} :=
  measure_union_le {ω | P1 ω ≤ α} {ω | P3 ω ≤ α / 2}

end

#print axioms fwe_iff
#print axioms fwe_iff_R1
#print axioms fwe_iff_R2
#print axioms volume_strips
#print axioms volume_fwe
#print axioms volume_fwe_twentieth
#print axioms inflation_twentieth
#print axioms inflation
#print axioms volume_fwe_R1
#print axioms volume_fwe_R2
#print axioms bound_R2
#print axioms measure_fwe
#print axioms measure_fwe_gt_iff
#print axioms prob_fwe_gt_iff
#print axioms measure_fwe_le

end HochbergCarry
