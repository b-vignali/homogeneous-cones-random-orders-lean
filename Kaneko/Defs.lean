module

public import Mathlib

/-!
# The definitions

These are the definitions of `Challenge.lean`, with the same text. The library and `Solution.lean`
use them.
-/

@[expose] public section

open MeasureTheory Set Module Filter ProbabilityTheory
open scoped ENNReal NNReal

namespace Kaneko

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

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

end Kaneko
