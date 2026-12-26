module

public import Kaneko.Defs
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Homothety
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# The clock (Section 2)

Volumes of intervals and the reversed triangle inequality with its equality case (Lemma 2.1).
-/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory Set Module Filter Topology
open scoped Pointwise ENNReal

namespace Kaneko

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The closed interval between `0` and `z`. -/
def Body (K : Set E) (z : E) : Set E := {u | u ∈ K ∧ z - u ∈ K}

/-- The volume of the interval between `0` and `z`. -/
noncomputable def V (K : Set E) (z : E) : ℝ := volume.real (Body K z)

/-- The clock. -/
noncomputable def L (K : Set E) (z : E) : ℝ := V K z ^ ((finrank ℝ E : ℝ)⁻¹)

namespace IsCone

variable {K : Set E} (hK : IsCone K)
include hK

theorem zero_mem : (0 : E) ∈ K := by
  obtain ⟨x, hx⟩ := hK.solid
  simpa using hK.smul_mem 0 le_rfl x (interior_subset hx)

theorem add_mem {x y : E} (hx : x ∈ K) (hy : y ∈ K) : x + y ∈ K := by
  have h := hK.convex hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h2 := hK.smul_mem 2 (by norm_num) _ h
  convert h2 using 1
  module

theorem int_add {x y : E} (hx : x ∈ interior K) (hy : y ∈ K) : x + y ∈ interior K := by
  have ho : IsOpen (interior K + {y}) := isOpen_interior.add_right
  have hs : interior K + {y} ⊆ K := by
    rintro _ ⟨a, ha, b, rfl, rfl⟩
    exact hK.add_mem (interior_subset ha) hy
  exact interior_maximal hs ho ⟨x, hx, y, rfl, rfl⟩

theorem add_int {x y : E} (hx : x ∈ K) (hy : y ∈ interior K) : x + y ∈ interior K := by
  rw [add_comm]; exact hK.int_add hy hx

theorem int_smul {t : ℝ} (ht : 0 < t) {x : E} (hx : x ∈ interior K) : t • x ∈ interior K := by
  have ho : IsOpen (t • interior K) := isOpen_interior.smul₀ ht.ne'
  have hs : t • interior K ⊆ K := by
    rintro _ ⟨a, ha, rfl⟩
    exact hK.smul_mem t ht.le a (interior_subset ha)
  exact interior_maximal hs ho ⟨x, hx, rfl⟩

theorem lt_trans {x y z : E} (h : Lt K x y) (h' : Lt K y z) : Lt K x z := by
  have := hK.int_add h (interior_subset h')
  unfold Lt; convert this using 1; abel

theorem zero_mem_body {z : E} (hz : z ∈ K) : (0 : E) ∈ Body K z := ⟨hK.zero_mem, by simpa⟩

theorem self_mem_body {z : E} (hz : z ∈ K) : z ∈ Body K z := ⟨hz, by simpa using hK.zero_mem⟩

theorem body_convex (z : E) : Convex ℝ (Body K z) := by
  intro a ha b hb s t hs ht hst
  refine ⟨hK.convex ha.1 hb.1 hs ht hst, ?_⟩
  have := hK.convex ha.2 hb.2 hs ht hst
  convert this using 1
  have : z = (s + t) • z := by rw [hst, one_smul]
  nth_rewrite 1 [this]
  module

theorem body_closed (z : E) : IsClosed (Body K z) :=
  hK.closed.inter (hK.closed.preimage (by fun_prop : Continuous fun u : E ↦ z - u))

theorem body_bounded (z : E) : Bornology.IsBounded (Body K z) := by
  classical
  by_cases hS : (K ∩ Metric.sphere (0 : E) 1).Nonempty
  · have hc : IsCompact (K ∩ Metric.sphere (0 : E) 1) :=
      (isCompact_sphere (0 : E) 1).inter_left hK.closed
    obtain ⟨k, hk, hmin⟩ := hc.exists_isMinOn hS
      (f := fun u ↦ Metric.infDist (-u) K) (by fun_prop)
    have hne : K.Nonempty := ⟨0, hK.zero_mem⟩
    have hpos : 0 < Metric.infDist (-k) K := by
      rw [← hK.closed.notMem_iff_infDist_pos hne]
      intro h
      have := hK.pointed k hk.1 h
      have h1 := hk.2
      simp [this] at h1
    set δ := Metric.infDist (-k) K
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨‖z‖ / δ, fun u hu ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    by_cases hu0 : u = 0
    · simp only [hu0, norm_zero]; positivity
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have h1 : ‖u‖⁻¹ • u ∈ K ∩ Metric.sphere (0 : E) 1 :=
      ⟨hK.smul_mem _ (by positivity) _ hu.1, by
        simp [norm_smul, hn.ne']⟩
    have h2 : δ ≤ Metric.infDist (-(‖u‖⁻¹ • u)) K := hmin h1
    have h3 : Metric.infDist (-(‖u‖⁻¹ • u)) K ≤ dist (-(‖u‖⁻¹ • u)) (‖u‖⁻¹ • (z - u)) :=
      Metric.infDist_le_dist_of_mem (hK.smul_mem _ (by positivity) _ hu.2)
    have h4 : dist (-(‖u‖⁻¹ • u)) (‖u‖⁻¹ • (z - u)) = ‖u‖⁻¹ * ‖z‖ := by
      rw [dist_eq_norm, show -(‖u‖⁻¹ • u) - ‖u‖⁻¹ • (z - u) = -(‖u‖⁻¹ • z) by module, norm_neg,
        norm_smul, norm_inv, norm_norm]
    rw [le_div_iff₀ hpos]
    have h5 := h2.trans (h3.trans h4.le)
    calc ‖u‖ * δ ≤ ‖u‖ * (‖u‖⁻¹ * ‖z‖) := by gcongr
      _ = ‖z‖ := by field_simp
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨0, fun u hu ↦ ?_⟩
    by_contra hne
    have hu0 : u ≠ 0 := by rintro rfl; simp at hne
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
    exact hS ⟨‖u‖⁻¹ • u, hK.smul_mem _ (by positivity) _ hu.1, by simp [norm_smul, hn.ne']⟩

theorem body_compact (z : E) : IsCompact (Body K z) :=
  Metric.isCompact_of_isClosed_isBounded (hK.body_closed z) (hK.body_bounded z)

omit hK in
theorem interior_body (z : E) : interior (Body K z) = Ivl K 0 z := by
  have h1 : Body K z = K ∩ (Homeomorph.subLeft z) ⁻¹' K := rfl
  rw [h1, interior_inter, ← Homeomorph.preimage_interior]
  ext u
  simp [Ivl, Lt]

theorem volume_ivl_zero (z : E) : volume (Ivl K 0 z) = volume (Body K z) := by
  rw [← interior_body]
  exact measure_interior_of_null_frontier ((hK.body_convex z).addHaar_frontier volume)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] hK in
theorem ivl_translate (x y a : E) : Ivl K (a + x) (a + y) = (fun u ↦ a + u) '' Ivl K x y := by
  ext u
  simp only [Ivl, Lt, mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨u - a, ⟨by convert h1 using 1; abel, by convert h2 using 1; abel⟩, by abel⟩
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    exact ⟨by convert h1 using 1; abel, by convert h2 using 1; abel⟩

theorem volume_ivl (x y : E) : volume (Ivl K x y) = volume (Body K (y - x)) := by
  have h := ivl_translate (K := K) 0 (y - x) x
  rw [add_zero, add_sub_cancel] at h
  rw [h, ← hK.volume_ivl_zero]
  rw [image_add_left, measure_preimage_add]

theorem isOpen_ivl (x y : E) : IsOpen (Ivl K x y) :=
  (isOpen_interior.preimage (by fun_prop : Continuous fun u : E ↦ u - x)).inter
    (isOpen_interior.preimage (by fun_prop : Continuous fun u : E ↦ y - u))

theorem mid_mem {x y : E} (h : Lt K x y) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    x + s • (y - x) ∈ Ivl K x y := by
  refine ⟨?_, ?_⟩
  · have := hK.int_smul h0 h
    unfold Lt; convert this using 1; abel
  · have := hK.int_smul (sub_pos.2 h1) h
    unfold Lt; convert this using 1; module

theorem ivl_nonempty {x y : E} (h : Lt K x y) : (Ivl K x y).Nonempty :=
  ⟨_, hK.mid_mem h (s := 1 / 2) (by norm_num) (by norm_num)⟩

theorem volume_ivl_pos {x y : E} (h : Lt K x y) : 0 < volume (Ivl K x y) :=
  (hK.isOpen_ivl x y).measure_pos volume (hK.ivl_nonempty h)

theorem volume_ivl_lt_top (x y : E) : volume (Ivl K x y) < ∞ := by
  rw [hK.volume_ivl]; exact (hK.body_compact _).measure_lt_top

theorem volume_body_ne_zero {z : E} (hz : z ∈ interior K) : volume (Body K z) ≠ 0 := by
  rw [← hK.volume_ivl_zero]
  exact (hK.volume_ivl_pos (by simpa [Lt] using hz)).ne'

theorem V_pos {z : E} (hz : z ∈ interior K) : 0 < V K z :=
  ENNReal.toReal_pos (hK.volume_body_ne_zero hz) (hK.body_compact z).measure_lt_top.ne

theorem L_pos {z : E} (hz : z ∈ interior K) : 0 < L K z := Real.rpow_pos_of_pos (hK.V_pos hz) _

theorem body_smul {t : ℝ} (ht : 0 < t) (z : E) : Body K (t • z) = t • Body K z := by
  ext u
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hK.smul_mem _ (by positivity) _ h1, ?_⟩
    have := hK.smul_mem t⁻¹ (by positivity) _ h2
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
  · rintro ⟨h1, h2⟩
    have h3 := hK.smul_mem t ht.le _ h1
    have h4 := hK.smul_mem t ht.le _ h2
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at h3
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at h4
    exact ⟨h3, h4⟩

theorem V_smul {t : ℝ} (ht : 0 < t) (z : E) : V K (t • z) = t ^ finrank ℝ E * V K z := by
  unfold V
  rw [hK.body_smul ht, measureReal_def, Measure.addHaar_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), abs_of_pos (by positivity), measureReal_def]

theorem L_smul (hn : finrank ℝ E ≠ 0) {t : ℝ} (ht : 0 < t) (z : E) :
    L K (t • z) = t * L K z := by
  unfold L
  have h0 : 0 ≤ V K z := measureReal_nonneg
  rw [hK.V_smul ht, Real.mul_rpow (by positivity) h0,
    Real.pow_rpow_inv_natCast ht.le hn]

theorem body_add_subset (z w : E) : Body K z + Body K w ⊆ Body K (z + w) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  refine ⟨hK.add_mem ha.1 hb.1, ?_⟩
  have := hK.add_mem ha.2 hb.2
  convert this using 1
  simp only; abel

/-- Lemma 2.1: superadditivity of the clock. -/
theorem L_add_le (hn : finrank ℝ E ≠ 0) {z w : E} (hz : z ∈ K) (hw : w ∈ K) :
    L K z + L K w ≤ L K (z + w) := by
  have hf : volume (Body K z + Body K w) ≠ ∞ :=
    ((measure_mono (hK.body_add_subset z w)).trans_lt (hK.body_compact _).measure_lt_top).ne
  refine (TauCeti.volume_real_rpow_add_volume_real_rpow_le hn ⟨0, hK.zero_mem_body hz⟩
    ⟨0, hK.zero_mem_body hw⟩ (hK.body_closed w).measurableSet.nullMeasurableSet hf).trans ?_
  exact Real.rpow_le_rpow measureReal_nonneg
    (measureReal_mono (hK.body_add_subset z w) (hK.body_compact _).measure_lt_top.ne)
    (by positivity)

/-- Lemma 2.1, equality case. -/
theorem eq_smul_of_L_add {z w : E} (hz : z ∈ interior K)
    (hw : w ∈ interior K) (h : L K (z + w) ≤ L K z + L K w) :
    ∃ r : ℝ, 0 < r ∧ w = r • z := by
  have hz' := interior_subset hz
  have hw' := interior_subset hw
  have key : volume.real ((1 : ℝ) • Body K z + (1 : ℝ) • Body K w) ^ ((finrank ℝ E : ℝ)⁻¹) ≤
      1 * volume.real (Body K z) ^ ((finrank ℝ E : ℝ)⁻¹) +
        1 * volume.real (Body K w) ^ ((finrank ℝ E : ℝ)⁻¹) := by
    rw [one_smul, one_smul, one_mul, one_mul]
    refine le_trans ?_ h
    exact Real.rpow_le_rpow measureReal_nonneg
      (measureReal_mono (hK.body_add_subset z w) (hK.body_compact _).measure_lt_top.ne)
      (by positivity)
  obtain ⟨v, r, hr, hv⟩ := (hK.body_convex z).exists_eq_vadd_smul_of_volume_real_rpow_le
    (hK.body_compact z) (hK.volume_body_ne_zero hz) (hK.body_convex w) (hK.body_compact w)
    (hK.volume_body_ne_zero hw) one_pos one_pos key
  have mem_iff : ∀ a, a ∈ Body K z → v + r • a ∈ Body K w := fun a ha ↦ by
    rw [hv]; exact ⟨r • a, ⟨a, ha, rfl⟩, rfl⟩
  have mem_ex : ∀ b, b ∈ Body K w → ∃ a ∈ Body K z, b = v + r • a := fun b hb ↦ by
    rw [hv] at hb
    obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hb
    exact ⟨a, ha, rfl⟩
  have hv0 : v = 0 := by
    have h1 : v ∈ K := by simpa using (mem_iff 0 (hK.zero_mem_body hz')).1
    obtain ⟨a, ha, h2⟩ := mem_ex 0 (hK.zero_mem_body hw')
    refine hK.pointed v h1 ?_
    have : -v = r • a := by rw [neg_eq_iff_add_eq_zero]; exact h2.symm
    rw [this]; exact hK.smul_mem r hr.le a ha.1
  subst hv0
  refine ⟨r, hr, ?_⟩
  have h1 := (mem_iff z (hK.self_mem_body hz')).2
  obtain ⟨a, ha, h2⟩ := mem_ex w (hK.self_mem_body hw')
  rw [zero_add] at h1 h2
  have h3 : -(w - r • z) ∈ K := by
    have := hK.smul_mem r hr.le _ ha.2
    convert this using 1
    rw [h2]; module
  exact sub_eq_zero.1 (hK.pointed _ h1 h3)

end IsCone
end Kaneko
