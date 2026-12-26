module

public import Kaneko

/-!
# The proofs of the statements of `Challenge.lean`

Each theorem is deduced from the library `Kaneko`.
-/

@[expose] public section

open MeasureTheory Set Module Filter ProbabilityTheory
open scoped ENNReal NNReal

namespace Kaneko

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {K : Set E}

/-- **Conjecture 1 of Kaneko.** If future-side factorization holds at every rank `n ≥ 1`, then the
cone is homogeneous. -/
theorem kaneko_conjecture (hK : IsCone K) {e : E} (he : e ∈ interior K)
    (h : ∀ n, 1 ≤ n → Factor K e n) : Homogeneous K := by
  exact homogeneous_of_factor hK he ((eventually_ge_atTop 1).mono h).frequently

/-- **Theorem 1.3.** The cone is homogeneous if and only if future-side factorization holds at every
rank, if and only if it holds at infinitely many ranks. The implication from homogeneity is due to
Kaneko. -/
theorem homogeneous_tfae_factor (hK : IsCone K) (hm : finrank ℝ E ≠ 0) {e : E}
    (he : e ∈ interior K) :
    List.TFAE [Homogeneous K, ∀ n, 1 ≤ n → Factor K e n, {n | Factor K e n}.Infinite] := by
  rw [← Nat.frequently_atTop_iff_infinite]
  have H := kaneko hK hm he
  have H1 : Homogeneous K → ∀ n, Factor K e n := (H.out 1 2).1
  tfae_have 1 → 2 := fun h n _ ↦ H1 h n
  tfae_have 2 → 3 := fun h ↦ ((eventually_ge_atTop 1).mono h).frequently
  tfae_have 3 → 1 := (H.out 3 1).1
  tfae_finish

/-- **Remark 5.1.** The same for past-side factorization, where the new point is above the others. -/
theorem homogeneous_tfae_pastFactor (hK : IsCone K) (hm : finrank ℝ E ≠ 0) {e : E}
    (he : e ∈ interior K) :
    List.TFAE [Homogeneous K, ∀ n, 1 ≤ n → PastFactor K e n,
      {n | PastFactor K e n}.Infinite] := by
  rw [← Nat.frequently_atTop_iff_infinite]
  have H := kaneko_past hK hm he
  have H1 : Homogeneous K → ∀ n, PastFactor K e n := (H.out 1 2).1
  tfae_have 1 → 2 := fun h n _ ↦ H1 h n
  tfae_have 2 → 3 := fun h ↦ ((eventually_ge_atTop 1).mono h).frequently
  tfae_have 3 → 1 := (H.out 3 1).1
  tfae_finish

section TwoCones

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {K' : Set F}

/-- **Theorem 1.4.** If the random orders of two intervals have the same laws for every number of
points, then the dimensions are equal and the intervals are affinely equivalent. -/
theorem affineEquiv_of_same_law (hK : IsCone K) (hK' : IsCone K') (hm : finrank ℝ E ≠ 0)
    (hm' : finrank ℝ F ≠ 0) {x y : E} {x' y' : F} (hxy : Lt K x y) (hxy' : Lt K' x' y')
    (hlaw : ∀ n R, IsOrder R → orderProb K x y n R = orderProb K' x' y' n R) :
    finrank ℝ E = finrank ℝ F ∧ ∃ A : E ≃ᵃ[ℝ] F, IsAffineEquiv K K' x y x' y' A := by
  refine same_law_affine hK hK' hm hm' hxy hxy' fun n R ↦ ?_
  by_cases hR : IsOrder R
  · exact hlaw n R hR
  · rw [orderProb_eq_zero hK hm hR, orderProb_eq_zero hK' hm' hR]

/-- **Theorem 1.5.** Let `φ` be a bijection between two open intervals that preserves the order in both
directions and multiplies the volumes of intervals by a constant. Then the dimensions are equal and
`φ` is the restriction of an affine bijection as in Theorem 1.4. The relation `x' < y'` and the
positivity of `κ` follow from the hypotheses. -/
theorem affine_of_order_isomorphism (hK : IsCone K) (hK' : IsCone K') (hm : finrank ℝ E ≠ 0)
    (hm' : finrank ℝ F ≠ 0) {x y : E} {x' y' : F} (hxy : Lt K x y) {κ : ℝ} {φ : E → F}
    (hbij : BijOn φ (Ivl K x y) (Ivl K' x' y'))
    (hlt : ∀ p ∈ Ivl K x y, ∀ q ∈ Ivl K x y, (Lt K p q ↔ Lt K' (φ p) (φ q)))
    (hvol : ∀ p ∈ Ivl K x y, ∀ q ∈ Ivl K x y, Lt K p q →
      volume.real (Ivl K' (φ p) (φ q)) = κ * volume.real (Ivl K p q)) :
    finrank ℝ E = finrank ℝ F ∧ ∃ A : E ≃ᵃ[ℝ] F, IsAffineEquiv K K' x y x' y' A ∧
      EqOn φ A (Ivl K x y) := by
  exact rigidity_affine hK hK' hm hm' hxy hbij hlt hvol

end TwoCones

/-- **Corollary 1.6.** A cone is homogeneous if and only if the random orders of all its open intervals
have the same laws. -/
theorem homogeneous_iff_intervals_same_law (hK : IsCone K) (hm : finrank ℝ E ≠ 0) :
    Homogeneous K ↔ ∀ x y x' y' : E, Lt K x y → Lt K x' y' →
      ∀ n R, IsOrder R → orderProb K x y n R = orderProb K x' y' n R := by
  rw [homogeneous_iff_same_law hK hm]
  refine ⟨fun h x y x' y' h1 h2 n R _ ↦ h x y x' y' h1 h2 n R, fun h x y x' y' h1 h2 n R ↦ ?_⟩
  by_cases hR : IsOrder R
  · exact h x y x' y' h1 h2 n R hR
  · rw [orderProb_eq_zero hK hm hR, orderProb_eq_zero hK hm hR]

/-- **Proposition 5.2, second sentence.** If the random order of `k` points does not have the same law in
two open intervals, then factorization fails at every rank `n ≥ 2k`, for every `e`. -/
theorem not_factor_of_law_ne (hK : IsCone K) (hm : finrank ℝ E ≠ 0) {k : ℕ} {x y x' y' : E}
    (hxy : Lt K x y) (hxy' : Lt K x' y') {R : Fin k → Fin k → Prop}
    (hne : orderProb K x y k R ≠ orderProb K x' y' k R) {n : ℕ} (hn : 2 * k ≤ n) {e : E}
    (he : e ∈ interior K) : ¬ Factor K e n := by
  exact not_factor_of_orderProb_ne hK hm hxy hxy' hne hn he

/-- **Proposition 5.2, first sentence.** If the cone is not homogeneous, then there is a number `k`, the
same for all `e`, such that factorization fails at every rank `n ≥ 2k`. -/
theorem factor_threshold (hK : IsCone K) (hm : finrank ℝ E ≠ 0) (hh : ¬ Homogeneous K) :
    ∃ k : ℕ, ∀ n, 2 * k ≤ n → ∀ e ∈ interior K, ¬ Factor K e n := by
  exact exists_threshold hK hm hh

end Kaneko
