module

public import Kaneko.Main

/-!
# Factorization and homogeneity (Section 5)
-/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory Set Module Filter Topology ProbabilityTheory
open scoped Pointwise ENNReal NNReal

namespace Kaneko

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {K : Set E}

theorem toRel_surj {n : ℕ} (R : Fin n → Fin n → Prop) : toRel (fun ij ↦ R ij.1 ij.2) = R := rfl

/-- `v(z)` near `z₀`: for `z₀ - ε (e - z₀) < z < z₀`, `v(z) ≤ (1 + ε)^m v(z₀)`. -/
theorem vol1_le (hK : IsCone K) {e z₀ z : E} (hz₀ : z₀ ∈ Ivl K 0 e)
    (hz : z ∈ Ivl K 0 e) {ε : ℝ} (hε : 0 < ε) (h : Lt K (z₀ - ε • (e - z₀)) z) :
    vol1 K e z ≤ ENNReal.ofReal ((1 + ε) ^ finrank ℝ E) * vol1 K e z₀ := by
  rw [vol1_eq hK hz, vol1_eq hK hz₀, mul_left_comm]
  gcongr
  have h1 : Ivl K z e ⊆ Ivl K (z₀ - ε • (e - z₀)) e := fun u hu ↦ ⟨hK.lt_trans h hu.1, hu.2⟩
  refine (measure_mono h1).trans (le_of_eq ?_)
  rw [hK.volume_ivl, hK.volume_ivl, show e - (z₀ - ε • (e - z₀)) = (1 + ε) • (e - z₀) by module,
    hK.body_smul (by positivity), Measure.addHaar_smul, abs_of_pos (by positivity)]

/-- From almost every `z` to every `z`. -/
theorem law_eq_everywhere (hK : IsCone K) {e : E} (he : e ∈ interior K) {k : ℕ}
    (m : Fin k × Fin k → Prop)
    (h : ∀ᵐ z ∂(unif K 0 e), (Measure.pi fun _ : Fin k ↦ unif K 0 e) (Up K k z ∩ matN K k ⁻¹' {m}) =
      (Measure.pi fun _ : Fin k ↦ unif K 0 e) (matN K k ⁻¹' {m}) * vol1 K e z ^ k)
    {z₀ : E} (hz₀ : z₀ ∈ Ivl K 0 e) :
    (Measure.pi fun _ : Fin k ↦ unif K 0 e) (Up K k z₀ ∩ matN K k ⁻¹' {m}) =
      (Measure.pi fun _ : Fin k ↦ unif K 0 e) (matN K k ⁻¹' {m}) * vol1 K e z₀ ^ k := by
  have h0e : Lt K 0 e := by simpa [Lt] using he
  have := isProb_unif hK h0e
  set μ := unif K 0 e
  set A := matN K k ⁻¹' {m}
  have hA : MeasurableSet A := measurable_matN K k (measurableSet_singleton m)
  set P := (Measure.pi fun _ : Fin k ↦ μ) A
  set v₀ := vol1 K e z₀
  have hv₀ : v₀ ≠ ∞ := vol1_ne_top hK he
  have hP1 : P ≤ 1 := prob_le_one
  -- good points just below `z₀`
  have near : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ z, z ∈ Ivl K 0 e ∧ Lt K z z₀ ∧
      vol1 K e z ≤ ENNReal.ofReal ((1 + ε) ^ finrank ℝ E) * v₀ ∧
      (Measure.pi fun _ : Fin k ↦ μ) (Up K k z ∩ A) = P * vol1 K e z ^ k := by
    have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, z₀ - ε • (e - z₀) ∈ Ivl K 0 e := by
      have : Tendsto (fun ε : ℝ ↦ z₀ - ε • (e - z₀)) (𝓝 0) (𝓝 (z₀ - (0 : ℝ) • (e - z₀))) := by
        apply Continuous.tendsto; fun_prop
      rw [zero_smul, sub_zero] at this
      exact (this.mono_left nhdsWithin_le_nhds).eventually ((hK.isOpen_ivl 0 e).mem_nhds hz₀)
    filter_upwards [hpos, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε h1 h2
    have h2 : 0 < ε := h2
    have hlt : Lt K (z₀ - ε • (e - z₀)) z₀ := by
      unfold Lt; rw [sub_sub_cancel]; exact hK.int_smul h2 hz₀.2
    have hsub := hK.ivl_subset h1 hz₀
    have hμ : μ (Ivl K (z₀ - ε • (e - z₀)) z₀) ≠ 0 := by
      rw [unif_apply hK, inter_eq_right.2 hsub]
      exact mul_ne_zero (ENNReal.inv_ne_zero.2 (hK.volume_ivl_lt_top _ _).ne)
        (hK.volume_ivl_pos hlt).ne'
    obtain ⟨z, hz, hzl⟩ : ∃ z ∈ Ivl K (z₀ - ε • (e - z₀)) z₀,
        (Measure.pi fun _ : Fin k ↦ μ) (Up K k z ∩ A) = P * vol1 K e z ^ k := by
      by_contra hcon
      push Not at hcon
      exact hμ (measure_mono_null (fun z hz ↦ hcon z hz) (ae_iff.1 h))
    exact ⟨z, hsub hz, hz.2, vol1_le hK hz₀ (hsub hz) h2 hz.1, hzl⟩
  have lim : Tendsto (fun ε : ℝ ↦ (ENNReal.ofReal ((1 + ε) ^ finrank ℝ E) * v₀) ^ k) (𝓝[>] 0)
      (𝓝 (v₀ ^ k)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((1 + ε) ^ finrank ℝ E)) (𝓝 0) (𝓝 1) := by
      have : Tendsto (fun ε : ℝ ↦ (1 + ε) ^ finrank ℝ E) (𝓝 0) (𝓝 ((1 + 0) ^ finrank ℝ E)) := by
        apply Continuous.tendsto; fun_prop
      simpa using ENNReal.tendsto_ofReal this
    have h2 := (ENNReal.Tendsto.mul_const h1 (Or.inr hv₀)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [one_mul] at h2
    exact (ENNReal.continuous_pow k).continuousAt.tendsto.comp h2
  have mono : ∀ {z}, Lt K z z₀ → Up K k z₀ ⊆ Up K k z := fun hz q hq i ↦ hK.lt_trans hz (hq i)
  set f₀ := (Measure.pi fun _ : Fin k ↦ μ) (Up K k z₀ ∩ A)
  have f₀t : f₀ ≠ ∞ := measure_ne_top _ _
  have vk : v₀ ^ k ≠ ∞ := ENNReal.pow_ne_top hv₀
  apply le_antisymm
  · refine ge_of_tendsto (ENNReal.Tendsto.const_mul lim (Or.inr (measure_ne_top _ _))) ?_
    filter_upwards [near] with ε ⟨z, _, hz2, hz3, hz4⟩
    calc f₀ ≤ (Measure.pi fun _ : Fin k ↦ μ) (Up K k z ∩ A) :=
          measure_mono (inter_subset_inter_left _ (mono hz2))
      _ = P * vol1 K e z ^ k := hz4
      _ ≤ _ := by gcongr
  · -- complement: `P v₀^k + v₀^k ≤ f₀ + v(z)^k`
    have lim2 : Tendsto (fun ε : ℝ ↦ f₀ + (ENNReal.ofReal ((1 + ε) ^ finrank ℝ E) * v₀) ^ k)
        (𝓝[>] 0) (𝓝 (f₀ + v₀ ^ k)) := tendsto_const_nhds.add lim
    have hle : P * v₀ ^ k + v₀ ^ k ≤ f₀ + v₀ ^ k := by
      refine ge_of_tendsto lim2 ?_
      filter_upwards [near] with ε ⟨z, _, hz2, hz3, hz4⟩
      have h1 : (Measure.pi fun _ : Fin k ↦ μ) (Up K k z ∩ A) + v₀ ^ k ≤ f₀ + vol1 K e z ^ k := by
        rw [← pi_Up hK he k z, ← pi_Up hK he k z₀]
        have hUm := measurableSet_Up K k z₀
        have d1 := measure_inter_add_sdiff (μ := Measure.pi fun _ : Fin k ↦ μ) (Up K k z ∩ A) hUm
        have d2 := measure_inter_add_sdiff (μ := Measure.pi fun _ : Fin k ↦ μ) (Up K k z) hUm
        have s1 : Up K k z ∩ A ∩ Up K k z₀ = Up K k z₀ ∩ A := by
          ext q; exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨mono hz2 h.1, h.2⟩, h.1⟩⟩
        have s2 : Up K k z ∩ Up K k z₀ = Up K k z₀ := inter_eq_right.2 (mono hz2)
        rw [s1] at d1
        rw [s2] at d2
        rw [← d1, ← d2, add_assoc, add_comm (_ : ℝ≥0∞) (Measure.pi (fun _ : Fin k ↦ μ) (Up K k z₀))]
        gcongr
        exact inter_subset_left
      have h2 : v₀ ≤ vol1 K e z := measure_mono fun u hu ↦ hK.lt_trans hz2 hu
      calc P * v₀ ^ k + v₀ ^ k ≤ P * vol1 K e z ^ k + v₀ ^ k := by gcongr
        _ ≤ f₀ + vol1 K e z ^ k := by rw [← hz4]; exact h1
        _ ≤ _ := by gcongr
    exact (ENNReal.add_le_add_iff_right vk).1 hle

/-- If factorization holds at one rank `n ≥ 2k`, then `k` points have the same law in all intervals
`I(z, e)` as in `I(0, e)`. -/
theorem same_law_of_factor_rank (hK : IsCone K) (hn : finrank ℝ E ≠ 0) {e : E} (he : e ∈ interior K)
    {k n : ℕ} (hnk : 2 * k ≤ n) (hF : Factor K e n) {z : E} (hz : z ∈ Ivl K 0 e)
    (R : Fin k → Fin k → Prop) : orderProb K z e k R = orderProb K 0 e k R := by
  rw [two_mul] at hnk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnk
  rw [add_assoc] at hF
  have h := law_eq_everywhere hK he _ (ae_law_eq hK hn he hF fun ij ↦ R ij.1 ij.2) hz
  rw [pi_Up_inter hK he hz (measurable_matN K k (measurableSet_singleton _)), mul_comm] at h
  have h' := (ENNReal.mul_left_inj (pow_ne_zero k (vol1_ne_zero hK hz))
    (ENNReal.pow_ne_top (vol1_ne_top hK he))).1 h
  rw [← orderProb_eq, ← orderProb_eq] at h'
  exact h'

/-- All intervals `I(z, e)` have the law of `I(0, e)`, if factorization holds at infinitely many
ranks. -/
theorem same_law_of_factor (hK : IsCone K) (hn : finrank ℝ E ≠ 0) {e : E} (he : e ∈ interior K)
    (hF : ∃ᶠ n in atTop, Factor K e n) {z : E} (hz : z ∈ Ivl K 0 e) (k : ℕ)
    (R : Fin k → Fin k → Prop) : orderProb K z e k R = orderProb K 0 e k R := by
  obtain ⟨n, hnk, hFn⟩ := (frequently_atTop.1 hF) (2 * k)
  exact same_law_of_factor_rank hK hn he hnk hFn hz R

/-- **Kaneko's Conjecture 1**, with factorization assumed at infinitely many ranks only. -/
theorem homogeneous_of_factor (hK : IsCone K) {e : E} (he : e ∈ interior K)
    (hF : ∃ᶠ n in atTop, Factor K e n) : Homogeneous K := by
  by_cases hn : finrank ℝ E = 0
  · have : Subsingleton E := finrank_zero_iff.1 hn
    exact fun u _ v _ ↦ ⟨LinearEquiv.refl ℝ E, image_id K, Subsingleton.elim _ _⟩
  have h0e : Lt K 0 e := by simpa [Lt] using he
  -- the orbit of `e` contains `I(0, e)`
  have h1 : ∀ u ∈ Ivl K 0 e, ∃ g : E ≃ₗ[ℝ] E, g '' K = K ∧ g e = u := by
    intro u hu
    have hz : e - u ∈ Ivl K 0 e := by
      refine ⟨?_, ?_⟩
      · have := hu.2; unfold Lt at this ⊢; rwa [sub_zero]
      · have := hu.1; unfold Lt at this ⊢; rwa [sub_sub_cancel, ← sub_zero u]
    obtain ⟨g, hg, hge⟩ := same_law hK hK hn hn h0e hz.2 fun n R ↦
      (same_law_of_factor hK hn he hF hz n R).symm
    exact ⟨g, hg, by simpa using hge⟩
  -- and hence the whole interior
  have h2 : ∀ u ∈ interior K, ∃ g : E ≃ₗ[ℝ] E, g '' K = K ∧ g e = u := by
    intro u hu
    have hc : Tendsto (fun t : ℝ ↦ e - t • u) (𝓝[>] 0) (𝓝 e) := by
      have : Tendsto (fun t : ℝ ↦ e - t • u) (𝓝 0) (𝓝 (e - (0 : ℝ) • u)) := by
        apply Continuous.tendsto; fun_prop
      rw [zero_smul, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, h3, h4⟩ := ((hc.eventually (isOpen_interior.mem_nhds he)).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    have h4 : 0 < t := h4
    obtain ⟨g, hg, hge⟩ := h1 (t • u) ⟨by simpa [Lt] using hK.int_smul h4 hu, h3⟩
    refine ⟨g.trans (LinearEquiv.smulOfNeZero ℝ E t⁻¹ (inv_ne_zero h4.ne')), ?_, ?_⟩
    · have : (g.trans (LinearEquiv.smulOfNeZero ℝ E t⁻¹ (inv_ne_zero h4.ne')) : E → E) =
          (fun x ↦ t⁻¹ • x) ∘ g := rfl
      rw [this, image_comp, hg]
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩; exact hK.smul_mem _ (by positivity) a ha
      · intro hx
        exact ⟨t • x, hK.smul_mem _ h4.le x hx, by
          simp only [smul_smul, inv_mul_cancel₀ h4.ne', one_smul]⟩
    · change t⁻¹ • g e = u
      rw [hge, smul_smul, inv_mul_cancel₀ h4.ne', one_smul]
  intro u hu v hv
  obtain ⟨g, hg, rfl⟩ := h2 u hu
  obtain ⟨g', hg', rfl⟩ := h2 v hv
  refine ⟨g.symm.trans g', ?_, by simp⟩
  have : (g.symm.trans g' : E → E) = g' ∘ g.symm := rfl
  have hs : g.symm '' K = K := by
    nth_rewrite 1 [← hg]
    exact g.toEquiv.symm_image_image K
  rw [this, image_comp, hs, hg']

/-- An affine equivalence of intervals preserves the order laws. -/
theorem orderProb_affine (hK : IsCone K) {x y x' y' : E} (hxy : Lt K x y)
    {g : E ≃ₗ[ℝ] E} (hg : g '' K = K) (he : g (y - x) = y' - x') (n : ℕ)
    (R : Fin n → Fin n → Prop) : orderProb K x' y' n R = orderProb K x y n R := by
  have hint : ∀ v, g v ∈ interior K ↔ v ∈ interior K := by
    have h1 := (g.toContinuousLinearEquiv.toHomeomorph).image_interior K
    have h2 : (g.toContinuousLinearEquiv.toHomeomorph : E → E) = g := rfl
    rw [h2, hg] at h1
    intro v
    constructor
    · intro hv; rw [← h1] at hv; obtain ⟨w, hw, e⟩ := hv; rwa [← g.injective e]
    · intro hv; rw [← h1]; exact ⟨v, hv, rfl⟩
  let T : E → E := fun u ↦ x' + g (u - x)
  have hT : Measurable T := by
    have : Continuous g := g.toContinuousLinearEquiv.continuous
    exact (by fun_prop : Continuous T).measurable
  have hlt : ∀ u v, Lt K (T u) (T v) ↔ Lt K u v := by
    intro u v
    unfold Lt
    rw [show T v - T u = g (v - u) by simp only [T, map_sub]; abel, hint]
  have hTx : T x = x' := by simp [T]
  have hTy : T y = y' := by simp only [T, he]; abel
  have hpre : T ⁻¹' Ivl K x' y' = Ivl K x y := by
    ext u
    simp only [mem_preimage, Ivl, mem_ofPred_eq]
    rw [← hTx, ← hTy, hlt, hlt]
  have hxy' : Lt K x' y' := by rw [← hTx, ← hTy, hlt]; exact hxy
  have := isProb_unif hK hxy
  have := isProb_unif hK hxy'
  obtain ⟨C, C0, Ct, hC⟩ : ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ∀ S, volume (T ⁻¹' S) = C * volume S := by
    refine ⟨ENNReal.ofReal |LinearMap.det (g.symm : E →ₗ[ℝ] E)|, ?_, ENNReal.ofReal_ne_top, ?_⟩
    · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_pos]
      exact (LinearEquiv.isUnit_det' g.symm).ne_zero
    · intro S
      have e1 : T ⁻¹' S = (fun u ↦ u - x) ⁻¹' (g ⁻¹' ((fun u ↦ x' + u) ⁻¹' S)) := rfl
      simp only [sub_eq_add_neg] at e1
      rw [e1, measure_preimage_add_right, Measure.addHaar_preimage_linearEquiv,
        measure_preimage_add]
  have hmp : MeasurePreserving T (unif K x y) (unif K x' y') := by
    refine ⟨hT, ?_⟩
    ext S hS
    rw [Measure.map_apply hT hS, unif_apply hK, unif_apply hK, ← hpre, ← preimage_inter, hC, hC,
      ENNReal.mul_inv (Or.inl C0) (Or.inl Ct), mul_mul_mul_comm, ENNReal.inv_mul_cancel C0 Ct,
      one_mul]
  have hpi := measurePreserving_pi (fun _ : Fin n ↦ unif K x y) (fun _ : Fin n ↦ unif K x' y')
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

/-- Kaneko's Proposition 1: factorization holds at every rank for a homogeneous cone. -/
theorem factor_of_homogeneous (hK : IsCone K) {e : E} (he : e ∈ interior K)
    (hn : finrank ℝ E ≠ 0) (h : Homogeneous K) (n : ℕ) : Factor K e n := by
  have h0e : Lt K 0 e := by simpa [Lt] using he
  have := isProb_unif hK h0e
  have hle : ∫⁻ z, vol1 K e z ^ n ∂(unif K 0 e) ≠ ∞ := by
    have v1 : ∀ z, vol1 K e z ≤ 1 := fun z ↦ prob_le_one
    have h1 : ∫⁻ z, vol1 K e z ^ n ∂(unif K 0 e) ≤ ∫⁻ _, 1 ∂(unif K 0 e) :=
      lintegral_mono fun z ↦ pow_le_one (v1 z) n
    rw [lintegral_one, measure_univ] at h1
    exact (h1.trans_lt ENNReal.one_lt_top).ne
  refine ⟨(∫⁻ z, vol1 K e z ^ n ∂(unif K 0 e)).toNNReal, fun R _ ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hle]
  obtain ⟨m, rfl⟩ : ∃ m, R = toRel m := ⟨fun ij ↦ R ij.1 ij.2, rfl⟩
  have hS : MeasurableSet (matN K n ⁻¹' {m}) := measurable_matN K n (measurableSet_singleton _)
  have e1 : orderProb K 0 e (n + 1) (addBot (toRel m)) =
      ∫⁻ z, (Measure.pi fun _ : Fin n ↦ unif K 0 e) (Up K n z ∩ matN K n ⁻¹' {m}) ∂(unif K 0 e) := by
    unfold orderProb
    rw [addBot_event hK hn m]
    exact pi_succ _ K hS
  have hfin : orderProb K 0 e n (toRel m) ≠ ∞ := by
    rw [orderProb_eq]; exact measure_ne_top _ _
  have e2 : ∀ᵐ z ∂(unif K 0 e), (Measure.pi fun _ : Fin n ↦ unif K 0 e)
      (Up K n z ∩ matN K n ⁻¹' {m}) = vol1 K e z ^ n * orderProb K 0 e n (toRel m) := by
    filter_upwards [ae_cond_mem (hK.isOpen_ivl 0 e).measurableSet] with z hz
    rw [pi_Up_inter hK he hz hS, ← orderProb_eq]
    obtain ⟨g, hg, hge⟩ := h e he (e - z) hz.2
    rw [orderProb_affine hK h0e hg (by rw [sub_zero, hge]) n (toRel m)]
  rw [e1, lintegral_congr_ae e2, lintegral_mul_const' _ _ hfin]

/-- **Theorem 1.3.** The following are equivalent: the cone is homogeneous; future-side
factorization holds at every rank; it holds at infinitely many ranks. -/
theorem kaneko (hK : IsCone K) (hn : finrank ℝ E ≠ 0) {e : E} (he : e ∈ interior K) :
    List.TFAE [Homogeneous K, ∀ n, Factor K e n, ∃ᶠ n in atTop, Factor K e n] := by
  tfae_have 1 → 2 := factor_of_homogeneous hK he hn
  tfae_have 2 → 3 := fun h ↦ Frequently.of_forall h
  tfae_have 3 → 1 := homogeneous_of_factor hK he
  tfae_finish

/-- **Corollary 1.6.** A cone is homogeneous if and only if all its intervals have the same law. -/
theorem homogeneous_iff_same_law (hK : IsCone K) (hn : finrank ℝ E ≠ 0) :
    Homogeneous K ↔ ∀ x y x' y' : E, Lt K x y → Lt K x' y' →
      ∀ n R, orderProb K x y n R = orderProb K x' y' n R := by
  constructor
  · intro h x y x' y' hxy hxy' n R
    obtain ⟨g, hg, hge⟩ := h _ hxy _ hxy'
    exact (orderProb_affine hK hxy hg hge n R).symm
  · intro h u hu v hv
    have hu' : Lt K 0 u := by simpa [Lt] using hu
    have hv' : Lt K 0 v := by simpa [Lt] using hv
    obtain ⟨g, hg, hge⟩ := same_law hK hK hn hn hu' hv' (h 0 u 0 v hu' hv')
    exact ⟨g, hg, by simpa using hge⟩

/-- If factorization holds at one rank `n ≥ 2k` for one point `e`, then `k` points have the same law in
all open intervals. -/
theorem orderProb_eq_of_factor (hK : IsCone K) (hn : finrank ℝ E ≠ 0) {e : E} (he : e ∈ interior K)
    {k n : ℕ} (hnk : 2 * k ≤ n) (hF : Factor K e n) {x y : E} (hxy : Lt K x y)
    (R : Fin k → Fin k → Prop) : orderProb K x y k R = orderProb K 0 e k R := by
  -- a small copy of `I(x, y)` with top `e`
  have hc : Tendsto (fun t : ℝ ↦ e - t • (y - x)) (𝓝[>] 0) (𝓝 e) := by
    have : Tendsto (fun t : ℝ ↦ e - t • (y - x)) (𝓝 0) (𝓝 (e - (0 : ℝ) • (y - x))) := by
      apply Continuous.tendsto; fun_prop
    rw [zero_smul, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, h3, h4⟩ := ((hc.eventually (isOpen_interior.mem_nhds he)).and
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  have h4 : 0 < t := h4
  have hz : e - t • (y - x) ∈ Ivl K 0 e := by
    refine ⟨by unfold Lt; rw [sub_zero]; exact h3, ?_⟩
    unfold Lt
    rw [sub_sub_cancel]
    exact hK.int_smul h4 hxy
  rw [← same_law_of_factor_rank hK hn he hnk hF hz R]
  refine (orderProb_affine hK hxy (g := LinearEquiv.smulOfNeZero ℝ E t h4.ne') ?_ ?_ k R).symm
  · ext v
    constructor
    · rintro ⟨a, ha, rfl⟩; exact hK.smul_mem _ h4.le a ha
    · intro hv
      exact ⟨t⁻¹ • v, hK.smul_mem _ (by positivity) v hv, by
        change t • t⁻¹ • v = v
        rw [smul_smul, mul_inv_cancel₀ h4.ne', one_smul]⟩
  · change t • (y - x) = _
    rw [sub_sub_cancel]

/-- **Proposition 5.2, second sentence.** If `k` points do not have the same law in two open
intervals, then factorization fails at every rank `n ≥ 2k`, for every `e`. -/
theorem not_factor_of_orderProb_ne (hK : IsCone K) (hn : finrank ℝ E ≠ 0) {k : ℕ} {x y x' y' : E}
    (hxy : Lt K x y) (hxy' : Lt K x' y') {R : Fin k → Fin k → Prop}
    (hne : orderProb K x y k R ≠ orderProb K x' y' k R) {n : ℕ} (hnk : 2 * k ≤ n) {e : E}
    (he : e ∈ interior K) : ¬ Factor K e n := fun hF ↦
  hne ((orderProb_eq_of_factor hK hn he hnk hF hxy R).trans
    (orderProb_eq_of_factor hK hn he hnk hF hxy' R).symm)

/-- **Proposition 5.2, first sentence.** If the cone is not homogeneous, then factorization fails at
every rank from some rank on, which does not depend on `e`. -/
theorem exists_threshold (hK : IsCone K) (hn : finrank ℝ E ≠ 0) (hh : ¬ Homogeneous K) :
    ∃ k : ℕ, ∀ n, 2 * k ≤ n → ∀ e ∈ interior K, ¬ Factor K e n := by
  rw [homogeneous_iff_same_law hK hn] at hh
  push Not at hh
  obtain ⟨x, y, x', y', hxy, hxy', k, R, hne⟩ := hh
  exact ⟨k, fun n hnk e he ↦ not_factor_of_orderProb_ne hK hn hxy hxy' hne hnk he⟩

end Kaneko
