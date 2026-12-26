module

public import Kaneko.Past

/-!
# Affine form of the statements

Theorems 1.4 and 1.5 of the paper, with the equality of dimensions, the affine map
`A u = x' + g (u - x)`, the end points and the image of the interval written out.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Set Module MeasureTheory

namespace Kaneko

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {K : Set E} {K' : Set F}

theorem lt_image_iff {g : E ≃ₗ[ℝ] F} (hg : g '' K = K') (u v : E) :
    Lt K' (g u) (g v) ↔ Lt K u v := by
  have h : interior K' = g '' interior K := by
    rw [← hg]
    exact (g.toContinuousLinearEquiv.toHomeomorph.image_interior K).symm
  rw [Lt, Lt, h, ← map_sub]
  exact g.injective.mem_set_image

theorem isAffineEquiv_of_linear {x y : E} {x' y' : F} {g : E ≃ₗ[ℝ] F} (hg : g '' K = K')
    (hxy : g (y - x) = y' - x') :
    ∃ A : E ≃ᵃ[ℝ] F, IsAffineEquiv K K' x y x' y' A ∧ ∀ u, A u = x' + g (u - x) := by
  let A : E ≃ᵃ[ℝ] F := (AffineEquiv.constVAdd ℝ E (-x)).trans
    (g.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ F x'))
  have hA : ∀ u, A u = x' + g (u - x) := fun u ↦ by
    simp [A, sub_eq_add_neg, add_comm]
  have hl : A x = x' := by simp [hA]
  have hr : A y = y' := by simp [hA, hxy]
  have hlt : ∀ u v, Lt K' (A u) (A v) ↔ Lt K u v := fun u v ↦ by
    rw [← lt_image_iff hg u v, hA, hA, Lt, Lt, map_sub, map_sub]
    simp
  refine ⟨A, ⟨hl, hr, ?_, ?_⟩, hA⟩
  · ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨by rw [← hl]; exact (hlt _ _).2 hu.1, by rw [← hr]; exact (hlt _ _).2 hu.2⟩
    · intro hw
      refine ⟨A.symm w, ⟨(hlt _ _).1 ?_, (hlt _ _).1 ?_⟩, by simp⟩
      · rw [hl]; simpa using hw.1
      · rw [hr]; simpa using hw.2
  · have : (A.linear : E → F) = g := by
      ext u
      have h := A.map_vadd x u
      rw [hA, hl] at h
      simpa [add_comm x'] using h.symm
    rw [this, hg]

/-- **Theorem 1.4**, affine form. -/
theorem same_law_affine (hK : IsCone K) (hK' : IsCone K') {x y : E} {x' y' : F}
    (hn : finrank ℝ E ≠ 0) (hn' : finrank ℝ F ≠ 0) (hxy : Lt K x y) (hxy' : Lt K' x' y')
    (hlaw : ∀ n R, orderProb K x y n R = orderProb K' x' y' n R) :
    finrank ℝ E = finrank ℝ F ∧ ∃ A : E ≃ᵃ[ℝ] F, IsAffineEquiv K K' x y x' y' A := by
  obtain ⟨g, hg, h⟩ := same_law hK hK' hn hn' hxy hxy' hlaw
  obtain ⟨A, hA, -⟩ := isAffineEquiv_of_linear hg h
  exact ⟨g.finrank_eq, A, hA⟩

/-- **Theorem 1.5**, affine form. -/
theorem rigidity_affine {x y : E} {x' y' : F} {κ : ℝ} {φ : E → F} (hK : IsCone K)
    (hK' : IsCone K') (hn : finrank ℝ E ≠ 0) (hn' : finrank ℝ F ≠ 0) (hxy : Lt K x y)
    (hbij : BijOn φ (Ivl K x y) (Ivl K' x' y'))
    (hlt : ∀ p ∈ Ivl K x y, ∀ q ∈ Ivl K x y, (Lt K p q ↔ Lt K' (φ p) (φ q)))
    (hvol : ∀ p ∈ Ivl K x y, ∀ q ∈ Ivl K x y, Lt K p q →
      volume.real (Ivl K' (φ p) (φ q)) = κ * volume.real (Ivl K p q)) :
    finrank ℝ E = finrank ℝ F ∧ ∃ A : E ≃ᵃ[ℝ] F, IsAffineEquiv K K' x y x' y' A ∧
      EqOn φ A (Ivl K x y) := by
  obtain ⟨g, hg, h, hφ⟩ := rigidity (φ := φ) (κ := κ) (x' := x') (y' := y') hK hK' hn hn' hxy
    ⟨hbij, hlt, hvol⟩
  obtain ⟨A, hA, hA'⟩ := isAffineEquiv_of_linear hg h
  exact ⟨g.finrank_eq, A, hA, fun p hp ↦ (hφ p hp).trans (hA' p).symm⟩

/-- A relation that is not a strict partial order has probability `0`. -/
theorem orderProb_eq_zero (hK : IsCone K) (hn : finrank ℝ E ≠ 0) {x y : E} {n : ℕ} {R : Fin n → Fin n → Prop}
    (hR : ¬ IsOrder R) : orderProb K x y n R = 0 := by
  rw [orderProb, show {p : Fin n → E | ∀ i j, Lt K (p i) (p j) ↔ R i j} = ∅ from ?_, measure_empty]
  refine eq_empty_of_forall_notMem fun p hp ↦ hR ⟨fun i h ↦ ?_, fun i j k h1 h2 ↦ ?_⟩
  · exact hK.lt_irrefl hn _ ((hp i i).2 h)
  · exact (hp i k).1 (hK.lt_trans ((hp i j).2 h1) ((hp j k).2 h2))

end Kaneko
