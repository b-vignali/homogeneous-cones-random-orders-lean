module

public import Kaneko.Match

/-!
# The law determines the interval (Section 4)
-/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory Set Module Filter Topology ProbabilityTheory
open scoped Pointwise ENNReal

namespace Kaneko

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
variable {K : Set E} {K' : Set F}

theorem isProb_unif (hK : IsCone K) {x y : E} (hxy : Lt K x y) :
    IsProbabilityMeasure (unif K x y) :=
  cond_isProbabilityMeasure_of_finite (hK.volume_ivl_pos hxy).ne' (hK.volume_ivl_lt_top x y).ne

theorem unif_apply (hK : IsCone K) (x y : E) (S : Set E) :
    unif K x y S = (volume (Ivl K x y))⁻¹ * volume (Ivl K x y ∩ S) :=
  cond_apply (hK.isOpen_ivl x y).measurableSet _ _

theorem measurableSet_lt (K : Set E) {α : Type*} [MeasurableSpace α] {f g : α → E}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {a | Lt K (f a) (g a)} :=
  (hg.sub hf) isOpen_interior.measurableSet

/-- The relation matrix of a sequence. -/
def mat (K : Set E) (ω : ℕ → E) : ℕ × ℕ → Prop := fun ij ↦ Lt K (ω ij.1) (ω ij.2)

theorem measurable_mat (K : Set E) : Measurable (mat K) := by
  refine measurable_pi_iff.2 fun ij ↦ ?_
  exact measurableSet_setOfPred.1 (measurableSet_lt K (measurable_pi_apply _) (measurable_pi_apply _))

theorem isProb_map_mat (hK : IsCone K) {x y : E} (hxy : Lt K x y) :
    IsProbabilityMeasure ((Measure.infinitePi fun _ : ℕ ↦ unif K x y).map (mat K)) := by
  have := isProb_unif hK hxy
  constructor
  rw [Measure.map_apply (measurable_mat K) MeasurableSet.univ, preimage_univ, measure_univ]

/-- Finite marginals of an i.i.d. sequence. -/
theorem marg {G : Type*} [MeasurableSpace G] (ν : Measure G) [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).map (fun ω (i : Fin n) ↦ ω i) =
      Measure.pi fun _ : Fin n ↦ ν := by
  classical
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have : (fun (ω : ℕ → G) (i : Fin n) ↦ ω i) ⁻¹' univ.pi s =
      Set.pi (Finset.range n) fun k ↦ if h : k < n then s ⟨k, h⟩ else univ := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, Finset.coe_range, mem_Iio]
    constructor
    · intro h k hk; rw [dite_eq_left hk]; exact h ⟨k, hk⟩ trivial
    · intro h i _; have := h i i.2; rwa [dite_eq_left i.2] at this
  rw [this, Measure.infinitePi_pi]
  · rw [Finset.prod_range]; simp
  · intro k hk; rw [dite_eq_left (Finset.mem_range.1 hk)]; exact hs _

/-- The relation matrix of a finite family. -/
def matN (K : Set E) (n : ℕ) (p : Fin n → E) : Fin n × Fin n → Prop :=
  fun ij ↦ Lt K (p ij.1) (p ij.2)

theorem measurable_matN (K : Set E) (n : ℕ) : Measurable (matN K n) :=
  measurable_pi_iff.2 fun _ ↦ measurableSet_setOfPred.1
    (measurableSet_lt K (measurable_pi_apply _) (measurable_pi_apply _))

/-- The law of the matrix is determined by the finite-dimensional laws. -/
theorem map_mat_eq (hK : IsCone K) (hK' : IsCone K') {x y : E} {x' y' : F} (hxy : Lt K x y)
    (hxy' : Lt K' x' y') (hlaw : ∀ n R, orderProb K x y n R = orderProb K' x' y' n R) :
    (Measure.infinitePi fun _ : ℕ ↦ unif K x y).map (mat K) =
      (Measure.infinitePi fun _ : ℕ ↦ unif K' x' y').map (mat K') := by
  classical
  have := isProb_unif hK hxy
  have := isProb_unif hK' hxy'
  have mNm := measurable_matN K
  have mNm' := measurable_matN K'
  have fin_eq : ∀ n, (Measure.pi fun _ : Fin n ↦ unif K x y).map (matN K n) =
      (Measure.pi fun _ : Fin n ↦ unif K' x' y').map (matN K' n) := by
    intro n
    refine Measure.ext_of_singleton fun m ↦ ?_
    rw [Measure.map_apply (mNm n) (measurableSet_singleton m),
      Measure.map_apply (mNm' n) (measurableSet_singleton m)]
    have := hlaw n fun i j ↦ m (i, j)
    unfold orderProb at this
    convert this using 2
    · ext p
      simp only [mem_preimage, mem_singleton_iff, funext_iff, Prod.forall, matN, eq_iff_iff,
        mem_ofPred_eq]
    · ext p
      simp only [mem_preimage, mem_singleton_iff, funext_iff, Prod.forall, matN, eq_iff_iff,
        mem_ofPred_eq]
  have key : ∀ J : Finset (ℕ × ℕ),
      ((Measure.infinitePi fun _ : ℕ ↦ unif K x y).map (mat K)).map J.restrict =
      ((Measure.infinitePi fun _ : ℕ ↦ unif K' x' y').map (mat K')).map J.restrict := by
    intro J
    obtain ⟨n, hn⟩ : ∃ n, ∀ ij ∈ J, ij.1 < n ∧ ij.2 < n := by
      refine ⟨(J.sup fun ij ↦ max ij.1 ij.2) + 1, fun ij h ↦ ?_⟩
      have := Finset.le_sup (f := fun ij : ℕ × ℕ ↦ max ij.1 ij.2) h
      omega
    let c : (Fin n × Fin n → Prop) → (J → Prop) := fun m ij ↦
      m (⟨ij.1.1, (hn _ ij.2).1⟩, ⟨ij.1.2, (hn _ ij.2).2⟩)
    have hc : Measurable c := measurable_pi_iff.2 fun ij ↦ measurable_pi_apply _
    rw [Measure.map_map (Finset.measurable_restrict J) (measurable_mat K),
      Measure.map_map (Finset.measurable_restrict J) (measurable_mat K')]
    have e1 : J.restrict ∘ mat K = (c ∘ matN K n) ∘ fun ω (i : Fin n) ↦ ω i := rfl
    have e2 : J.restrict ∘ mat K' = (c ∘ matN K' n) ∘ fun ω (i : Fin n) ↦ ω i := rfl
    rw [e1, e2, ← Measure.map_map (hc.comp (mNm n)) (by fun_prop),
      ← Measure.map_map (hc.comp (mNm' n)) (by fun_prop), marg, marg,
      ← Measure.map_map hc (mNm n), ← Measure.map_map hc (mNm' n), fin_eq]
  have := isProb_map_mat hK hxy
  exact IsProjectiveLimit.unique
    (P := fun J ↦ ((Measure.infinitePi fun _ : ℕ ↦ unif K x y).map (mat K)).map J.restrict)
    (fun J ↦ rfl) fun J ↦ (key J).symm

/-- Almost every sequence has the right frequency in a given set. -/
theorem ae_freq {G : Type*} [MeasurableSpace G] (ν : Measure G) [IsProbabilityMeasure ν]
    {S : Set G} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν), Tendsto (freq ω S) atTop (𝓝 (ν.real S)) := by
  let X : ℕ → (ℕ → G) → ℝ := fun k ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (ω k)
  have hg : Measurable (S.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hS
  have hev : ∀ k, MeasurePreserving (fun ω : ℕ → G ↦ ω k) (Measure.infinitePi fun _ : ℕ ↦ ν) ν :=
    fun k ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) k
  have hi : iIndepFun X (Measure.infinitePi fun _ : ℕ ↦ ν) :=
    iIndepFun_infinitePi (Ω := fun _ : ℕ ↦ G) (𝓧 := fun _ ↦ ℝ) (P := fun _ : ℕ ↦ ν)
      (X := fun _ ↦ S.indicator fun _ ↦ (1 : ℝ)) (fun _ ↦ hg)
  have hint : Integrable (S.indicator fun _ ↦ (1 : ℝ)) ν := (integrable_const 1).indicator hS
  have h := strong_law_ae_real X ((hev 0).integrable_comp_of_integrable hint)
    (fun i j hij ↦ hi.indepFun hij) fun i ↦
      ⟨(show Measurable (X i) from hg.comp (measurable_pi_apply i)).aemeasurable,
        (show Measurable (X 0) from hg.comp (measurable_pi_apply 0)).aemeasurable, by
        change Measure.map ((S.indicator fun _ ↦ (1 : ℝ)) ∘ fun ω : ℕ → G ↦ ω i) _ =
          Measure.map ((S.indicator fun _ ↦ (1 : ℝ)) ∘ fun ω : ℕ → G ↦ ω 0) _
        rw [← Measure.map_map hg (measurable_pi_apply i), ← Measure.map_map hg (measurable_pi_apply 0),
          (hev i).map_eq, (hev 0).map_eq]⟩
  have hE : (∫ ω, X 0 ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν)) = ν.real S := by
    have h1 := integral_map (μ := Measure.infinitePi fun _ : ℕ ↦ ν)
      (measurable_pi_apply (0 : ℕ)).aemeasurable (f := S.indicator fun _ ↦ (1 : ℝ))
      hg.aestronglyMeasurable
    rw [(hev 0).map_eq, integral_indicator_const _ hS, smul_eq_mul, mul_one] at h1
    exact h1.symm
  rw [hE] at h
  filter_upwards [h] with ω hω using hω

theorem unif_real (hK : IsCone K) {x y p q : E} (hp : p ∈ Ivl K x y) (hq : q ∈ Ivl K x y) :
    (unif K x y).real (Ivl K p q) = volume.real (Ivl K p q) / volume.real (Ivl K x y) := by
  rw [measureReal_def, unif_apply hK, inter_eq_right.2 (hK.ivl_subset hp hq), ENNReal.toReal_mul,
    ENNReal.toReal_inv, inv_mul_eq_div]; rfl

/-- Almost every sequence of independent uniform points is good. -/
theorem ae_good (hK : IsCone K) {x y : E} (hxy : Lt K x y) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ unif K x y), Good K x y ω := by
  have := isProb_unif hK hxy
  have hIm := (hK.isOpen_ivl x y).measurableSet
  have h1 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ unif K x y), ∀ k, ω k ∈ Ivl K x y := by
    refine ae_all_iff.2 fun k ↦ ?_
    have := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ unif K x y) k
    exact this.quasiMeasurePreserving.ae (ae_cond_mem hIm)
  let D := TopologicalSpace.denseSeq E
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq E
  have h2 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ unif K x y), ∀ i j,
      Tendsto (freq ω (Ivl K (D i) (D j))) atTop (𝓝 ((unif K x y).real (Ivl K (D i) (D j)))) :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ae_freq _ (hK.isOpen_ivl _ _).measurableSet
  have h3 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ unif K x y),
      ∀ U ∈ TopologicalSpace.countableBasis E,
      Tendsto (freq ω U) atTop (𝓝 ((unif K x y).real U)) :=
    (ae_ball_iff (TopologicalSpace.countable_countableBasis E)).2 fun U hU ↦
      ae_freq _ (TopologicalSpace.isOpen_of_mem_countableBasis hU).measurableSet
  filter_upwards [h1, h2, h3] with ω w1 w2 w3
  refine ⟨w1, fun U hU hne ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
  · obtain ⟨u, huU, huI⟩ := hne
    obtain ⟨B, hB, huB, hBU⟩ :=
      (TopologicalSpace.isBasis_countableBasis E).exists_subset_of_mem_open huU hU
    have hpos : 0 < (unif K x y).real B := by
      have hBo := TopologicalSpace.isOpen_of_mem_countableBasis hB
      refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
      rw [unif_apply hK]
      refine mul_ne_zero (ENNReal.inv_ne_zero.2 (hK.volume_ivl_lt_top x y).ne) ?_
      exact (((hK.isOpen_ivl x y).inter hBo).measure_pos volume ⟨u, huI, huB⟩).ne'
    by_contra hcon
    push Not at hcon
    have : freq ω B = fun _ ↦ 0 := by
      ext n
      unfold freq
      rw [Finset.sum_eq_zero fun k _ ↦ indicator_of_notMem (fun h ↦ hcon k (hBU h)) _, zero_div]
    have h := w3 B hB
    rw [this] at h
    exact hpos.ne (tendsto_nhds_unique tendsto_const_nhds h)
  · -- sandwich between intervals with ends in the dense sequence
    set v := volume.real (Ivl K x y)
    have v0 : 0 < v := ENNReal.toReal_pos (hK.volume_ivl_pos hxy).ne' (hK.volume_ivl_lt_top x y).ne
    set d := q - p
    have hd : d ∈ interior K := hpq
    have hdin : ∀ {a b : E}, Lt K a b → ∃ i, D i ∈ Ivl K a b := fun hab ↦
      hD.exists_mem_open (hK.isOpen_ivl _ _) (hK.ivl_nonempty hab)
    have hlim : ∀ c : ℝ, Tendsto (fun ε : ℝ ↦ (1 + c * ε) ^ finrank ℝ E * V K d / v) (𝓝[>] 0)
        (𝓝 (V K d / v)) := by
      intro c
      have : Tendsto (fun ε : ℝ ↦ (1 + c * ε) ^ finrank ℝ E * V K d / v) (𝓝 0)
          (𝓝 ((1 + c * 0) ^ finrank ℝ E * V K d / v)) := by
        apply Continuous.tendsto; fun_prop
      simp only [mul_zero, add_zero, one_pow, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    rw [hK.volume_real_ivl]
    have step : ∀ (e : E) (s : ℝ), Lt K (e - s • d) e ↔ s • d ∈ interior K := by
      intro e s; unfold Lt; rw [sub_sub_cancel]
    have step' : ∀ (e : E) (s : ℝ), Lt K e (e + s • d) ↔ s • d ∈ interior K := by
      intro e s; unfold Lt; rw [add_sub_cancel_left]
    refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · have e1 := (hlim (-2)).eventually (lt_mem_nhds hc)
      have e2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
      obtain ⟨ε, h1, h2, h3⟩ := (e1.and e2).exists
      have hs := hK.int_smul h2 hd
      obtain ⟨i, hi⟩ := hdin ((step' p ε).2 hs)
      obtain ⟨j, hj⟩ := hdin ((step q ε).2 hs)
      have hsub1 : Ivl K (D i) (D j) ⊆ Ivl K p q := fun u hu ↦
        ⟨hK.lt_trans hi.1 hu.1, hK.lt_trans hu.2 hj.2⟩
      have hsub2 : Ivl K (p + ε • d) (q - ε • d) ⊆ Ivl K (D i) (D j) := fun u hu ↦
        ⟨hK.lt_trans hi.2 hu.1, hK.lt_trans hu.2 hj.1⟩
      have hm1 := hK.mid_mem hpq h2 (h3.trans (by norm_num))
      have hm2 := hK.mid_mem hpq (sub_pos.2 (h3.trans (by norm_num))) (sub_lt_self 1 h2)
      have e3 : p + (1 - ε) • (q - p) = q - ε • d := by simp only [d]; module
      rw [e3] at hm2
      have hval : (1 + -2 * ε) ^ finrank ℝ E * V K d / v ≤ (unif K x y).real (Ivl K (D i) (D j)) := by
        refine le_trans (le_of_eq ?_) (measureReal_mono hsub2 (measure_ne_top _ _))
        rw [unif_real hK (hK.ivl_subset hp hq hm1) (hK.ivl_subset hp hq hm2), hK.volume_real_ivl,
          show q - ε • d - (p + ε • d) = (1 + -2 * ε) • d by simp only [d]; module,
          hK.V_smul (by linarith)]
      filter_upwards [(w2 i j).eventually (lt_mem_nhds (h1.trans_le hval))] with n hn
      exact hn.trans_le (freq_mono ω hsub1 n)
    · have e1 := (hlim 2).eventually (gt_mem_nhds hc)
      have e4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, p - ε • d ∈ Ivl K x y := by
        have : Tendsto (fun ε : ℝ ↦ p - ε • d) (𝓝 0) (𝓝 (p - (0 : ℝ) • d)) := by
          apply Continuous.tendsto; fun_prop
        rw [zero_smul, sub_zero] at this
        exact (this.mono_left nhdsWithin_le_nhds).eventually ((hK.isOpen_ivl x y).mem_nhds hp)
      have e5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, q + ε • d ∈ Ivl K x y := by
        have : Tendsto (fun ε : ℝ ↦ q + ε • d) (𝓝 0) (𝓝 (q + (0 : ℝ) • d)) := by
          apply Continuous.tendsto; fun_prop
        rw [zero_smul, add_zero] at this
        exact (this.mono_left nhdsWithin_le_nhds).eventually ((hK.isOpen_ivl x y).mem_nhds hq)
      obtain ⟨ε, h1, h2, h3, h4⟩ := (e1.and ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and (e4.and e5))).exists
      have h2 : 0 < ε := h2
      have hs := hK.int_smul h2 hd
      obtain ⟨i, hi⟩ := hdin ((step p ε).2 hs)
      obtain ⟨j, hj⟩ := hdin ((step' q ε).2 hs)
      have hsub1 : Ivl K p q ⊆ Ivl K (D i) (D j) := fun u hu ↦
        ⟨hK.lt_trans hi.2 hu.1, hK.lt_trans hu.2 hj.1⟩
      have hsub2 : Ivl K (D i) (D j) ⊆ Ivl K (p - ε • d) (q + ε • d) := fun u hu ↦
        ⟨hK.lt_trans hi.1 hu.1, hK.lt_trans hu.2 hj.2⟩
      have hval : (unif K x y).real (Ivl K (D i) (D j)) ≤ (1 + 2 * ε) ^ finrank ℝ E * V K d / v := by
        refine le_trans (measureReal_mono hsub2 (measure_ne_top _ _)) (le_of_eq ?_)
        rw [unif_real hK h3 h4, hK.volume_real_ivl,
          show q + ε • d - (p - ε • d) = (1 + 2 * ε) • d by simp only [d]; module,
          hK.V_smul (by positivity)]
      filter_upwards [(w2 i j).eventually (gt_mem_nhds (hval.trans_lt h1))] with n hn
      exact (freq_mono ω hsub1 n).trans_lt hn

/-- For almost every matrix there is a good sequence with this matrix. -/
theorem ae_exists_good (hK : IsCone K) {x y : E} (hxy : Lt K x y) :
    ∀ᵐ m ∂((Measure.infinitePi fun _ : ℕ ↦ unif K x y).map (mat K)),
      ∃ ω, mat K ω = m ∧ Good K x y ω := by
  have := isProb_unif hK hxy
  set P := Measure.infinitePi fun _ : ℕ ↦ unif K x y
  have hmeas : MeasurableSet {z : (ℕ × ℕ → Prop) × (ℕ → E) | mat K z.2 = z.1} :=
    measurableSet_eq_fun ((measurable_mat K).comp measurable_snd) measurable_fst
  have h0 : ∀ᵐ z ∂(P.map fun ω ↦ (mat K ω, ω)), mat K z.2 = z.1 ∧ Good K x y z.2 := by
    have h1 : ∀ᵐ z ∂(P.map fun ω ↦ (mat K ω, ω)), mat K z.2 = z.1 :=
      (ae_map_iff ((measurable_mat K).prodMk measurable_id).aemeasurable hmeas).2
        (Eventually.of_forall fun ω ↦ rfl)
    have h2 : ∀ᵐ z ∂(P.map fun ω ↦ (mat K ω, ω)), Good K x y z.2 := by
      have hq : QuasiMeasurePreserving (Prod.snd : (ℕ × ℕ → Prop) × (ℕ → E) → _)
          (P.map fun ω ↦ (mat K ω, ω)) P := by
        refine ⟨measurable_snd.aemeasurable, ?_⟩
        rw [Measure.map_map (f := fun ω : ℕ → E ↦ (mat K ω, ω)) measurable_snd
          ((measurable_mat K).prodMk measurable_id)]
        have : (Prod.snd ∘ fun ω : ℕ → E ↦ (mat K ω, ω)) = id := rfl
        rw [this, Measure.map_id]
      exact hq.ae (ae_good hK hxy)
    exact h1.and h2
  have h1 := compProd_map_condDistrib (μ := P) (X := mat K) (Y := id)
    (measurable_mat K).aemeasurable aemeasurable_id
  rw [show (fun a ↦ (mat K a, id a)) = fun ω : ℕ → E ↦ (mat K ω, ω) from rfl] at h1
  rw [← h1] at h0
  filter_upwards [Measure.ae_ae_of_ae_compProd h0] with m hm
  obtain ⟨ω, hω⟩ := hm.exists
  exact ⟨ω, hω⟩

/-- **Theorem 1.4.** If two intervals have the same order laws, they are affinely equivalent. -/
theorem same_law (hK : IsCone K) (hK' : IsCone K') {x y : E} {x' y' : F}
    (hn : finrank ℝ E ≠ 0) (hn' : finrank ℝ F ≠ 0) (hxy : Lt K x y)
    (hxy' : Lt K' x' y') (hlaw : ∀ n R, orderProb K x y n R = orderProb K' x' y' n R) :
    ∃ g : E ≃ₗ[ℝ] F, g '' K = K' ∧ g (y - x) = y' - x' := by
  have := isProb_unif hK hxy
  have e := map_mat_eq hK hK' hxy hxy' hlaw
  have h1 := ae_exists_good hK hxy
  have h2 := ae_exists_good hK' hxy'
  rw [← e] at h2
  have := isProb_map_mat hK hxy
  obtain ⟨m, ⟨ω, hm, hω⟩, ω', hm', hω'⟩ := (h1.and h2).exists
  obtain ⟨φ, κ, h⟩ := exists_iso_of_good hK hK' hxy hxy' hω hω' fun i j ↦ by
    have := congrFun (hm.trans hm'.symm) (i, j)
    exact iff_of_eq this
  obtain ⟨g, h1, h2, -⟩ := rigidity hK hK' hn hn' hxy h
  exact ⟨g, h1, h2⟩

end Kaneko
