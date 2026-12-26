module

public import Mathlib

/-!
# Characterizing homogeneous cones by random orders on one interval

Statements from B. Vignali, *Characterizing homogeneous cones by random orders on one
interval* (2026). Theorem numbers are those of this article. This file imports Mathlib only.

A closed convex cone `K` with nonempty interior that contains no line orders the space: `x < y` if
`y - x` is an interior point of `K`. In positive dimension, independent uniform
points in an open interval `I(x, y) = {z | x < z < y}` form a random partial order. *Future-side factorization* at rank `n` says
that the probability that `n + 1` points of `I(0, e)` have the order `0̂ ⊕ R` (a lowest point, and the
order `R` on the `n` others) is a constant `c_n`, independent of `R`, times the probability that `n`
points have the order `R`, for every partial order `R`.

S. Kaneko, *Box-space sprinklings, sequential growth and the Lorentz cone* (2026),
doi:10.5281/zenodo.23146498, proved factorization for homogeneous cones (Proposition 1) and conjectured
the converse (Conjecture 1). The converse is `kaneko_conjecture` below.

The space `E` is any finite-dimensional real inner product space, for instance
`EuclideanSpace ℝ (Fin m)`, with its Lebesgue measure `volume`. The hypothesis `finrank ℝ E ≠ 0` means
`m ≥ 1`, as in the article. `kaneko_conjecture` is stated without it: in dimension `0` it is trivially
true, but `Lt` is not a strict order there, and the probabilistic reading above does not apply.
Indices start at `0`.
-/

@[expose] public section

open MeasureTheory Set Module Filter ProbabilityTheory
open scoped ENNReal NNReal

namespace Kaneko

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## Definitions -/

/-- A closed convex cone with nonempty interior that contains no line. -/
structure IsCone (K : Set E) : Prop where
  closed : IsClosed K
  convex : Convex ℝ K
  smul_mem : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K
  pointed : ∀ x ∈ K, -x ∈ K → x = 0
  solid : (interior K).Nonempty

/-- The relation `x < y` of a cone: `y - x` is an interior point of `K`. If `IsCone K` and the
dimension is at least `1`, it is a strict order. -/
def Lt (K : Set E) (x y : E) : Prop := y - x ∈ interior K

/-- The open interval `I(x, y) = {z | x < z < y}`. -/
def Ivl (K : Set E) (x y : E) : Set E := {z | Lt K x z ∧ Lt K z y}

/-- For `x < y`, the uniform probability measure on the open interval `I(x, y)`: Lebesgue measure
conditioned on `I(x, y)`. If `I(x, y)` is empty, it is the zero measure. -/
noncomputable def unif (K : Set E) (x y : E) : Measure E := volume[|Ivl K x y]

/-- The probability that `n` independent uniform points `p 0, …, p (n-1)` of `I(x, y)` satisfy
`p i < p j ↔ R i j` for all `i`, `j`. If `x < y` and the dimension is at least `1`, then, when `R`
runs through the strict partial orders on `Fin n`, these numbers are the law of the random order of
the `n` points; for other relations `R` they are `0`. -/
noncomputable def orderProb (K : Set E) (x y : E) (n : ℕ) (R : Fin n → Fin n → Prop) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin n ↦ unif K x y) {p | ∀ i j, Lt K (p i) (p j) ↔ R i j}

/-- The cone is homogeneous: its linear automorphisms act transitively on its interior. -/
def Homogeneous (K : Set E) : Prop :=
  ∀ u ∈ interior K, ∀ v ∈ interior K, ∃ g : E ≃ₗ[ℝ] E, g '' K = K ∧ g u = v

/-- `R` is a strict partial order. -/
def IsOrder {n : ℕ} (R : Fin n → Fin n → Prop) : Prop :=
  (∀ i, ¬ R i i) ∧ ∀ i j k, R i j → R j k → R i k

/-- The order `0̂ ⊕ R` on `{0, …, n}`: the new point `0` is below everything, and the points
`1, …, n` have the order `R`. -/
def addBot {n : ℕ} (R : Fin n → Fin n → Prop) : Fin (n + 1) → Fin (n + 1) → Prop :=
  fun i j ↦ Fin.cases (motive := fun _ ↦ Prop) (j ≠ 0)
    (fun i' ↦ Fin.cases (motive := fun _ ↦ Prop) False (fun j' ↦ R i' j') j) i

/-- The order `R ⊕ 1̂` on `{0, …, n}`: the new point, labeled `0`, is above everything, and the
points `1, …, n` have the order `R`. -/
def addTop {n : ℕ} (R : Fin n → Fin n → Prop) : Fin (n + 1) → Fin (n + 1) → Prop :=
  fun i j ↦ Fin.cases (motive := fun _ ↦ Prop) (i ≠ 0)
    (fun j' ↦ Fin.cases (motive := fun _ ↦ Prop) False (fun i' ↦ R i' j') i) j

/-- Future-side factorization at rank `n`, for the interval `I(0, e)` (Definition 1.1). -/
def Factor (K : Set E) (e : E) (n : ℕ) : Prop :=
  ∃ c : ℝ≥0, ∀ R : Fin n → Fin n → Prop, IsOrder R →
    orderProb K 0 e (n + 1) (addBot R) = c * orderProb K 0 e n R

/-- Past-side factorization at rank `n`, for the interval `I(0, e)` (Remark 5.1). -/
def PastFactor (K : Set E) (e : E) (n : ℕ) : Prop :=
  ∃ c : ℝ≥0, ∀ R : Fin n → Fin n → Prop, IsOrder R →
    orderProb K 0 e (n + 1) (addTop R) = c * orderProb K 0 e n R

/-- `A` is an affine bijection that maps `x` to `x'`, `y` to `y'` and `I(x, y)` onto `I(x', y')`, and
whose linear part maps the cone `K` onto the cone `K'`. -/
structure IsAffineEquiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (K : Set E) (K' : Set F) (x y : E) (x' y' : F) (A : E ≃ᵃ[ℝ] F) : Prop where
  left : A x = x'
  right : A y = y'
  image : A '' Ivl K x y = Ivl K' x' y'
  cone : A.linear '' K = K'

/-! ## Factorization and homogeneity -/

variable {K : Set E}

/-- **Conjecture 1 of Kaneko.** If future-side factorization holds at every rank `n ≥ 1`, then the
cone is homogeneous. -/
theorem kaneko_conjecture (hK : IsCone K) {e : E} (he : e ∈ interior K)
    (h : ∀ n, 1 ≤ n → Factor K e n) : Homogeneous K := by
  sorry

/-- **Theorem 1.3.** The cone is homogeneous if and only if future-side factorization holds at every
rank, if and only if it holds at infinitely many ranks. The implication from homogeneity is due to
Kaneko. -/
theorem homogeneous_tfae_factor (hK : IsCone K) (hm : finrank ℝ E ≠ 0) {e : E}
    (he : e ∈ interior K) :
    List.TFAE [Homogeneous K, ∀ n, 1 ≤ n → Factor K e n, {n | Factor K e n}.Infinite] := by
  sorry

/-- **Remark 5.1.** The same for past-side factorization, where the new point is above the others. -/
theorem homogeneous_tfae_pastFactor (hK : IsCone K) (hm : finrank ℝ E ≠ 0) {e : E}
    (he : e ∈ interior K) :
    List.TFAE [Homogeneous K, ∀ n, 1 ≤ n → PastFactor K e n,
      {n | PastFactor K e n}.Infinite] := by
  sorry

/-! ## Two results on arbitrary cones -/

section TwoCones

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {K' : Set F}

/-- **Theorem 1.4.** If the random orders of two intervals have the same laws for every number of
points, then the dimensions are equal and the intervals are affinely equivalent. -/
theorem affineEquiv_of_same_law (hK : IsCone K) (hK' : IsCone K') (hm : finrank ℝ E ≠ 0)
    (hm' : finrank ℝ F ≠ 0) {x y : E} {x' y' : F} (hxy : Lt K x y) (hxy' : Lt K' x' y')
    (hlaw : ∀ n R, IsOrder R → orderProb K x y n R = orderProb K' x' y' n R) :
    finrank ℝ E = finrank ℝ F ∧ ∃ A : E ≃ᵃ[ℝ] F, IsAffineEquiv K K' x y x' y' A := by
  sorry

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
  sorry

end TwoCones

/-- **Corollary 1.6.** A cone is homogeneous if and only if the random orders of all its open intervals
have the same laws. -/
theorem homogeneous_iff_intervals_same_law (hK : IsCone K) (hm : finrank ℝ E ≠ 0) :
    Homogeneous K ↔ ∀ x y x' y' : E, Lt K x y → Lt K x' y' →
      ∀ n R, IsOrder R → orderProb K x y n R = orderProb K x' y' n R := by
  sorry

/-- **Proposition 5.2, second sentence.** If the random order of `k` points does not have the same law in
two open intervals, then factorization fails at every rank `n ≥ 2k`, for every `e`. -/
theorem not_factor_of_law_ne (hK : IsCone K) (hm : finrank ℝ E ≠ 0) {k : ℕ} {x y x' y' : E}
    (hxy : Lt K x y) (hxy' : Lt K x' y') {R : Fin k → Fin k → Prop}
    (hne : orderProb K x y k R ≠ orderProb K x' y' k R) {n : ℕ} (hn : 2 * k ≤ n) {e : E}
    (he : e ∈ interior K) : ¬ Factor K e n := by
  sorry

/-- **Proposition 5.2, first sentence.** If the cone is not homogeneous, then there is a number `k`, the
same for all `e`, such that factorization fails at every rank `n ≥ 2k`. -/
theorem factor_threshold (hK : IsCone K) (hm : finrank ℝ E ≠ 0) (hh : ¬ Homogeneous K) :
    ∃ k : ℕ, ∀ n, 2 * k ≤ n → ∀ e ∈ interior K, ¬ Factor K e n := by
  sorry

end Kaneko
