module

public import Kaneko.Past

/-! Tests of the definitions: they are neither empty nor contradictory. -/

@[expose] public section

set_option linter.unusedSectionVars false

open Set Module MeasureTheory
open scoped ENNReal

namespace Kaneko

/-- The half-line is a cone in the sense of `IsCone`. -/
theorem isCone_Ici : IsCone (Ici (0 : ℝ)) where
  closed := isClosed_Ici
  convex := convex_Ici 0
  smul_mem t ht x hx := mul_nonneg ht hx
  pointed x hx hx' := le_antisymm (by simpa using hx') hx
  solid := ⟨1, by simp⟩

theorem homogeneous_Ici : Homogeneous (Ici (0 : ℝ)) := by
  intro u hu v hv
  simp only [interior_Ici, mem_Ioi] at hu hv
  have h : 0 < v / u := div_pos hv hu
  refine ⟨LinearEquiv.smulOfNeZero ℝ ℝ (v / u) h.ne', ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨a, ha, rfl⟩; exact mul_nonneg h.le ha
    · intro hx
      exact ⟨(v / u)⁻¹ * x, mul_nonneg (inv_nonneg.2 h.le) hx, by
        change v / u * ((v / u)⁻¹ * x) = x
        field_simp⟩
  · change v / u * u = v; field_simp

/-- In dimension one the interval `I(0,1)` is `(0,1)` with its usual order. -/
theorem lt_Ici (x y : ℝ) : Lt (Ici (0 : ℝ)) x y ↔ x < y := by simp [Lt]

/-- The factorization does hold in dimension one, at every rank. -/
theorem factor_Ici (n : ℕ) : Factor (Ici (0 : ℝ)) 1 n :=
  factor_of_homogeneous isCone_Ici (by simp) (by simp) homogeneous_Ici n

/-- The probabilities of all orders add up to one. -/
theorem sum_orderProb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E} (hK : IsCone K)
    {x y : E} (hxy : Lt K x y) (n : ℕ) :
    ∑' m : Fin n × Fin n → Prop, orderProb K x y n (toRel m) = 1 := by
  have := isProb_unif hK hxy
  simp only [orderProb_eq]
  rw [← measure_iUnion]
  · rw [show (⋃ m, matN K n ⁻¹' {m}) = univ by ext q; simp, measure_univ]
  · intro a b hab
    refine disjoint_left.2 fun q h1 h2 ↦ hab ?_
    exact (mem_singleton_iff.1 h1).symm.trans (mem_singleton_iff.1 h2)
  · exact fun m ↦ measurable_matN K n (measurableSet_singleton m)

/-- The statement in `ℝ^m` with its usual coordinates. -/
example {m : ℕ} (hm : m ≠ 0) {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCone K)
    {e : EuclideanSpace ℝ (Fin m)} (he : e ∈ interior K) (h : ∀ n, Factor K e n) :
    Homogeneous K :=
  ((kaneko hK (by simpa using hm) he).out 1 2).2 h

end Kaneko
