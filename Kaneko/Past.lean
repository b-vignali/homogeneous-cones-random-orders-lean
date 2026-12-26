module

public import Kaneko.Final

/-!
# The past side (Remark 5.1)
-/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory Set Module Filter Topology ProbabilityTheory
open scoped Pointwise ENNReal NNReal

namespace Kaneko

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {K : Set E}

/-- The reflection `u ↦ e - u` reverses the order and preserves the uniform measure. -/
theorem orderProb_reverse (hK : IsCone K) {e : E} (he : e ∈ interior K) (n : ℕ)
    (R : Fin n → Fin n → Prop) :
    orderProb K 0 e n (fun i j ↦ R j i) = orderProb K 0 e n R := by
  have := isProb_unif hK (x := 0) (y := e) (by simpa [Lt] using he)
  have hT : Measurable fun u : E ↦ e - u := by fun_prop
  have hlt : ∀ u v, Lt K (e - u) (e - v) ↔ Lt K v u := by
    intro u v; unfold Lt; rw [sub_sub_sub_cancel_left]
  have hpre : (fun u : E ↦ e - u) ⁻¹' Ivl K 0 e = Ivl K 0 e := by
    ext u
    have h1 := hlt e u
    have h2 := hlt u 0
    rw [sub_self] at h1
    rw [sub_zero] at h2
    simp only [mem_preimage, Ivl, mem_ofPred_eq]
    rw [h1, h2, and_comm]
  have hmp : MeasurePreserving (fun u : E ↦ e - u) (unif K 0 e) (unif K 0 e) := by
    refine ⟨hT, ?_⟩
    ext S hS
    rw [Measure.map_apply hT hS, unif_apply hK, unif_apply hK]
    nth_rewrite 2 [← hpre]
    rw [← preimage_inter, (Measure.measurePreserving_sub_left volume e).measure_preimage
      ((hK.isOpen_ivl 0 e).measurableSet.inter hS).nullMeasurableSet]
  have hpi := measurePreserving_pi (fun _ : Fin n ↦ unif K 0 e) (fun _ : Fin n ↦ unif K 0 e)
    fun _ ↦ hmp
  unfold orderProb
  have hms : MeasurableSet {p : Fin n → E | ∀ i j, Lt K (p i) (p j) ↔ R i j} := by
    have := measurable_matN K n (measurableSet_singleton fun ij : Fin n × Fin n ↦ R ij.1 ij.2)
    convert this using 1
    ext p
    simp only [mem_preimage, mem_singleton_iff, funext_iff, Prod.forall, matN, eq_iff_iff,
      mem_ofPred_eq]
  rw [← hpi.measure_preimage hms.nullMeasurableSet]
  congr 1
  ext p
  simp only [mem_preimage, mem_ofPred_eq, hlt]
  exact forall_comm

/-- The two factorizations are equivalent, rank by rank. -/
theorem pastFactor_iff (hK : IsCone K) {e : E} (he : e ∈ interior K) (n : ℕ) :
    PastFactor K e n ↔ Factor K e n := by
  have key : ∀ R : Fin n → Fin n → Prop,
      orderProb K 0 e (n + 1) (addTop R) = orderProb K 0 e (n + 1) (addBot fun i j ↦ R j i) := by
    intro R
    rw [← orderProb_reverse hK he]
    congr 1
  constructor <;> rintro ⟨c, hc⟩ <;> refine ⟨c, fun R hR ↦ ?_⟩
  · have hR' : IsOrder fun i j ↦ R j i := ⟨hR.1, fun i j k h h' ↦ hR.2 k j i h' h⟩
    have := hc _ hR'
    rwa [key fun i j ↦ R j i, orderProb_reverse hK he n R] at this
  · have hR' : IsOrder fun i j ↦ R j i := ⟨hR.1, fun i j k h h' ↦ hR.2 k j i h' h⟩
    rw [key, hc _ hR', orderProb_reverse hK he n R]

/-- **Remark 5.1: Theorem 1.3 for the past side.** -/
theorem kaneko_past (hK : IsCone K) (hn : finrank ℝ E ≠ 0) {e : E} (he : e ∈ interior K) :
    List.TFAE [Homogeneous K, ∀ n, PastFactor K e n, ∃ᶠ n in atTop, PastFactor K e n] := by
  simp only [pastFactor_iff hK he]
  exact kaneko hK hn he

end Kaneko
