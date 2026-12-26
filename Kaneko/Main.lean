module

public import Kaneko.Law

/-!
# The variance computation (Section 5)
-/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory Set Module Filter Topology ProbabilityTheory
open scoped Pointwise ENNReal NNReal

namespace Kaneko

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {K : Set E}

theorem IsCone.zero_notMem_int (hK : IsCone K) (hn : finrank ℝ E ≠ 0) : (0 : E) ∉ interior K := by
  intro h
  have : ∀ v : E, v = 0 := by
    have key : ∀ v : E, v ∈ K := by
      intro v
      have hc : Tendsto (fun t : ℝ ↦ t • v) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) := by
          apply Continuous.tendsto; fun_prop
        rw [zero_smul] at this
        exact this.mono_left nhdsWithin_le_nhds
      obtain ⟨t, h1, h2⟩ := ((hc.eventually (isOpen_interior.mem_nhds h)).and
        (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
      have h2 : 0 < t := h2
      have := hK.smul_mem t⁻¹ (by positivity) _ (interior_subset h1)
      rwa [smul_smul, inv_mul_cancel₀ h2.ne', one_smul] at this
    exact fun v ↦ hK.pointed v (key v) (key (-v))
  have : Subsingleton E := ⟨fun a b ↦ by rw [this a, this b]⟩
  exact hn (finrank_zero_of_subsingleton)

theorem IsCone.lt_irrefl (hK : IsCone K) (hn : finrank ℝ E ≠ 0) (x : E) : ¬ Lt K x x := by
  unfold Lt; rw [sub_self]; exact hK.zero_notMem_int hn

theorem IsCone.lt_asymm (hK : IsCone K) (hn : finrank ℝ E ≠ 0) {x y : E} (h : Lt K x y) :
    ¬ Lt K y x := fun h' ↦ hK.lt_irrefl hn x (hK.lt_trans h h')

/-- Relations as elements of the finite type used for `matN`. -/
def toRel {n : ℕ} (m : Fin n × Fin n → Prop) : Fin n → Fin n → Prop := fun i j ↦ m (i, j)

theorem orderProb_eq (K : Set E) (x y : E) (n : ℕ) (m : Fin n × Fin n → Prop) :
    orderProb K x y n (toRel m) =
      (Measure.pi fun _ : Fin n ↦ unif K x y) (matN K n ⁻¹' {m}) := by
  unfold orderProb
  congr 1
  ext p
  simp only [mem_preimage, mem_singleton_iff, funext_iff, Prod.forall, matN, eq_iff_iff,
    mem_ofPred_eq, toRel]

/-- The configurations of `n` points above `z`. -/
def Up (K : Set E) (n : ℕ) (z : E) : Set (Fin n → E) := {q | ∀ i, Lt K z (q i)}

theorem Up_eq_pi (K : Set E) (n : ℕ) (z : E) :
    Up K n z = univ.pi fun _ : Fin n ↦ {u | Lt K z u} := by
  ext q; simp [Up]

theorem measurableSet_Up (K : Set E) (n : ℕ) (z : E) : MeasurableSet (Up K n z) := by
  rw [Up_eq_pi]
  exact MeasurableSet.univ_pi fun _ ↦ (isOpen_lt_right K z).measurableSet

section Prod

variable (μ : Measure E) [IsProbabilityMeasure μ]

/-- Independence of the first `a` and the last `b` points. -/
theorem pi_split {a b : ℕ} {A : Set (Fin a → E)} {B : Set (Fin b → E)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    (Measure.pi fun _ : Fin (a + b) ↦ μ)
      {q | (fun i ↦ q (Fin.castAdd b i)) ∈ A ∧ (fun i ↦ q (Fin.natAdd a i)) ∈ B} =
      (Measure.pi fun _ : Fin a ↦ μ) A * (Measure.pi fun _ : Fin b ↦ μ) B := by
  have h1 := (measurePreserving_piCongrLeft (fun _ : Fin (a + b) ↦ μ) finSumFinEquiv).symm
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b ↦ μ)
  have h := h2.comp h1
  have h3 := h.measure_preimage (hA.prod hB).nullMeasurableSet
  rw [Measure.prod_prod] at h3
  rw [← h3]
  rfl

omit μ [IsProbabilityMeasure μ] in
theorem measurableSet_above (K : Set E) {n : ℕ} {S : Set (Fin n → E)} (hS : MeasurableSet S) :
    MeasurableSet {w : E × (Fin n → E) | w.2 ∈ Up K n w.1 ∩ S} := by
  have h1 : {w : E × (Fin n → E) | w.2 ∈ Up K n w.1} = ⋂ i, {w | Lt K w.1 (w.2 i)} := by
    ext w; simp [Up]
  have h2 : MeasurableSet {w : E × (Fin n → E) | w.2 ∈ Up K n w.1} := by
    rw [h1]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt K measurable_fst
      ((measurable_pi_apply i).comp measurable_snd)
  exact h2.inter (hS.preimage measurable_snd)

theorem measurable_Up_inter (K : Set E) {n : ℕ} {S : Set (Fin n → E)} (hS : MeasurableSet S) :
    Measurable fun z ↦ (Measure.pi fun _ : Fin n ↦ μ) (Up K n z ∩ S) :=
  measurable_measure_prodMk_left (measurableSet_above K hS)

/-- Conditioning on the first point. -/
theorem pi_succ (K : Set E) {n : ℕ} {S : Set (Fin n → E)} (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin (n + 1) ↦ μ)
      {p | (fun i : Fin n ↦ p i.succ) ∈ Up K n (p 0) ∩ S} =
      ∫⁻ z, (Measure.pi fun _ : Fin n ↦ μ) (Up K n z ∩ S) ∂μ := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
  have hm := measurableSet_above K hS
  have h3 := h.measure_preimage hm.nullMeasurableSet
  rw [Measure.prod_apply hm] at h3
  rw [← mul_one ((Measure.pi fun _ : Fin (n + 1) ↦ μ) _), mul_one]
  exact h3

end Prod

/-- The event of the order `0̂ ⊕ R`. -/
theorem addBot_event (hK : IsCone K) (hn : finrank ℝ E ≠ 0) {n : ℕ} (m : Fin n × Fin n → Prop) :
    {p : Fin (n + 1) → E | ∀ i j, Lt K (p i) (p j) ↔ addBot (toRel m) i j} =
      {p | (fun i : Fin n ↦ p i.succ) ∈ Up K n (p 0) ∩ matN K n ⁻¹' {m}} := by
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, Up, mem_preimage, mem_singleton_iff, funext_iff,
    Prod.forall, matN, eq_iff_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ (h 0 i.succ).2 ?_, fun i j ↦ ?_⟩
    · simp [addBot]
    · rw [h i.succ j.succ]; simp [addBot, toRel]
  · rintro ⟨h1, h2⟩ i j
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
    · simpa [addBot] using hK.lt_irrefl hn (p 0)
    · simpa [addBot] using h1 j
    · simpa [addBot] using hK.lt_asymm hn (h1 i)
    · simpa [addBot, toRel] using h2 i j

theorem isOrder_of_mat (hK : IsCone K) (hn : finrank ℝ E ≠ 0) {n : ℕ} (q : Fin n → E) :
    IsOrder (toRel (matN K n q)) :=
  ⟨fun i ↦ hK.lt_irrefl hn (q i), fun _ _ _ h h' ↦ hK.lt_trans h h'⟩

/-- Factorization at rank `n`, summed over a set of orders. -/
theorem factor_sum (hK : IsCone K) (hn : finrank ℝ E ≠ 0) {e : E} (he : e ∈ interior K) {n : ℕ}
    {c : ℝ≥0} (hc : ∀ R : Fin n → Fin n → Prop, IsOrder R →
      orderProb K 0 e (n + 1) (addBot R) = c * orderProb K 0 e n R)
    (S : Set (Fin n × Fin n → Prop)) :
    ∫⁻ z, (Measure.pi fun _ : Fin n ↦ unif K 0 e) (Up K n z ∩ matN K n ⁻¹' S) ∂(unif K 0 e) =
      c * (Measure.pi fun _ : Fin n ↦ unif K 0 e) (matN K n ⁻¹' S) := by
  have := isProb_unif hK (x := 0) (y := e) (by simpa [Lt] using he)
  set μ := unif K 0 e
  have hmN := measurable_matN K n
  let τ : (Fin (n + 1) → E) → (Fin n → E) := fun p i ↦ p i.succ
  have hτ : Measurable τ := by fun_prop
  let A : Set (Fin (n + 1) → E) := {p | τ p ∈ Up K n (p 0)}
  have hA : MeasurableSet A := by
    have : A = ⋂ i : Fin n, {p | Lt K (p 0) (p i.succ)} := by ext p; simp [A, Up, τ]
    rw [this]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt K (measurable_pi_apply _)
      (measurable_pi_apply _)
  have hS : MeasurableSet S := (Set.toFinite S).measurableSet
  have hcm : Measurable fun p ↦ matN K n (τ p) := hmN.comp hτ
  have key : ((Measure.pi fun _ : Fin (n + 1) ↦ μ).restrict A).map (fun p ↦ matN K n (τ p)) =
      (c : ℝ≥0∞) • (Measure.pi fun _ : Fin n ↦ μ).map (matN K n) := by
    refine Measure.ext_of_singleton fun m ↦ ?_
    have hm := measurableSet_singleton m
    rw [Measure.map_apply hcm hm, Measure.restrict_apply (hcm hm),
      smul_apply, Measure.map_apply hmN hm, smul_eq_mul, ← orderProb_eq]
    have e1 : (fun p ↦ matN K n (τ p)) ⁻¹' {m} ∩ A =
        {p | (fun i : Fin n ↦ p i.succ) ∈ Up K n (p 0) ∩ matN K n ⁻¹' {m}} := by
      ext p; exact and_comm
    rw [e1, ← addBot_event hK hn]
    by_cases hR : IsOrder (toRel m)
    · exact hc _ hR
    · have z1 : matN K n ⁻¹' {m} = ∅ := by
        ext q
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro rfl; exact hR (isOrder_of_mat hK hn q)
      rw [orderProb_eq, addBot_event hK hn, z1]
      simp
  have h := congrArg (fun ν ↦ ν S) key
  simp only [smul_apply, smul_eq_mul] at h
  rw [Measure.map_apply hcm hS, Measure.restrict_apply (hcm hS),
    Measure.map_apply hmN hS] at h
  rw [← h, ← pi_succ μ K (hmN hS)]
  congr 1
  ext p; exact and_comm

/-- `v(z)`: the probability that a point lies above `z`. -/
noncomputable def vol1 (K : Set E) (e z : E) : ℝ≥0∞ := unif K 0 e {u | Lt K z u}

theorem pi_Up (hK : IsCone K) {e : E} (he : e ∈ interior K) (n : ℕ) (z : E) :
    (Measure.pi fun _ : Fin n ↦ unif K 0 e) (Up K n z) = vol1 K e z ^ n := by
  have := isProb_unif hK (x := 0) (y := e) (by simpa [Lt] using he)
  rw [Up_eq_pi, Measure.pi_pi]; simp [vol1]

theorem ivl_inter {e z : E} (hK : IsCone K) (hz : z ∈ Ivl K 0 e) :
    Ivl K 0 e ∩ {u | Lt K z u} = Ivl K z e := by
  ext u
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hK.lt_trans hz.1 h.1, h.2⟩, h.1⟩⟩

/-- `I(z, e)` seen from `I(0, e)`. -/
theorem unif_cond (hK : IsCone K) {e z : E} (hz : z ∈ Ivl K 0 e) :
    unif K z e = (unif K 0 e)[|{u | Lt K z u}] := by
  unfold unif
  rw [cond_cond_eq_cond_inter' (hK.isOpen_ivl _ _).measurableSet
    (isOpen_lt_right K z).measurableSet (hK.volume_ivl_lt_top _ _).ne, ivl_inter hK hz]

theorem vol1_eq (hK : IsCone K) {e z : E} (hz : z ∈ Ivl K 0 e) :
    vol1 K e z = (volume (Ivl K 0 e))⁻¹ * volume (Ivl K z e) := by
  unfold vol1; rw [unif_apply hK, ivl_inter hK hz]

theorem vol1_ne_zero (hK : IsCone K) {e z : E} (hz : z ∈ Ivl K 0 e) : vol1 K e z ≠ 0 := by
  rw [vol1_eq hK hz]
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 (hK.volume_ivl_lt_top _ _).ne)
    (hK.volume_ivl_pos hz.2).ne'

theorem vol1_ne_top (hK : IsCone K) {e z : E} (he : e ∈ interior K) : vol1 K e z ≠ ∞ := by
  have := isProb_unif hK (x := 0) (y := e) (by simpa [Lt] using he)
  exact measure_ne_top _ _

/-- The order law of `I(z, e)` in terms of points of `I(0, e)`. -/
theorem pi_Up_inter (hK : IsCone K) {e z : E} (he : e ∈ interior K) (hz : z ∈ Ivl K 0 e) {n : ℕ}
    {S : Set (Fin n → E)} (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin n ↦ unif K 0 e) (Up K n z ∩ S) =
      vol1 K e z ^ n * (Measure.pi fun _ : Fin n ↦ unif K z e) S := by
  have := isProb_unif hK (x := 0) (y := e) (by simpa [Lt] using he)
  have := isProb_unif hK hz.2
  have h0 := vol1_ne_zero hK hz
  have h1 := vol1_ne_top (z := z) hK he
  have key : (Measure.pi fun _ : Fin n ↦ unif K 0 e).restrict (Up K n z) =
      (vol1 K e z ^ n) • (Measure.pi fun _ : Fin n ↦ unif K z e) := by
    rw [Up_eq_pi, Measure.restrict_pi_pi]
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [smul_apply, Measure.pi_pi, smul_eq_mul]
    have e1 : ∀ i, (unif K 0 e).restrict {u | Lt K z u} (s i) = vol1 K e z * unif K z e (s i) := by
      intro i
      rw [unif_cond hK hz, cond_apply (isOpen_lt_right K z).measurableSet,
        Measure.restrict_apply (hs i), inter_comm, ← mul_assoc]
      change _ = vol1 K e z * (vol1 K e z)⁻¹ * _
      rw [ENNReal.mul_inv_cancel h0 h1, one_mul]
    simp only [e1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have := congrArg (fun ν ↦ ν S) key
  simp only [smul_apply, smul_eq_mul] at this
  rw [← this, Measure.restrict_apply hS, inter_comm]

/-- `E[v^n (ℓ - P)²] = 0`, written with `f = v^k ℓ` and `n = 2k + r`. -/
theorem variance_zero (μ : Measure E) (f v : E → ℝ) (P c : ℝ) (k r : ℕ) (hv : ∀ z, 0 ≤ v z)
    (j0 : Integrable (fun z ↦ v z ^ (k + (k + r))) μ)
    (j1 : Integrable (fun z ↦ f z * v z ^ (k + r)) μ)
    (j2 : Integrable (fun z ↦ f z * (f z * v z ^ r)) μ)
    (k0 : ∫ z, v z ^ (k + (k + r)) ∂μ = c)
    (k1 : ∫ z, f z * v z ^ (k + r) ∂μ = c * P)
    (k2 : ∫ z, f z * (f z * v z ^ r) ∂μ = c * (P * P)) :
    ∀ᵐ z ∂μ, v z ^ r * (f z - P * v z ^ k) ^ 2 = 0 := by
  have a1 := j1.const_mul (2 * P)
  have a0 := j0.const_mul (P ^ 2)
  have hg : (fun z ↦ v z ^ r * (f z - P * v z ^ k) ^ 2) = fun z ↦ (f z * (f z * v z ^ r) -
      2 * P * (f z * v z ^ (k + r))) + P ^ 2 * v z ^ (k + (k + r)) := by
    ext z; ring
  have hint : Integrable (fun z ↦ v z ^ r * (f z - P * v z ^ k) ^ 2) μ := by
    rw [hg]; exact (j2.sub a1).add a0
  have hzero : ∫ z, v z ^ r * (f z - P * v z ^ k) ^ 2 ∂μ = 0 := by
    have s1 := integral_add (j2.sub a1) a0
    have s2 := integral_sub j2 a1
    rw [integral_const_mul] at s2
    rw [integral_const_mul] at s1
    simp only [Pi.sub_apply] at s1
    rw [s2, k0, k1, k2] at s1
    rw [hg, s1]
    ring
  have h0 : 0 ≤ fun z ↦ v z ^ r * (f z - P * v z ^ k) ^ 2 := fun z ↦
    mul_nonneg (pow_nonneg (hv z) _) (sq_nonneg _)
  exact (integral_eq_zero_iff_of_nonneg h0 hint).1 hzero

/-- The variance argument: `ℓ_{z,k} = P_k` for almost every `z`. -/
theorem ae_law_eq (hK : IsCone K) (hn : finrank ℝ E ≠ 0) {e : E} (he : e ∈ interior K)
    {k r : ℕ} (hF : Factor K e (k + (k + r))) (m : Fin k × Fin k → Prop) :
    ∀ᵐ z ∂(unif K 0 e), (Measure.pi fun _ : Fin k ↦ unif K 0 e) (Up K k z ∩ matN K k ⁻¹' {m}) =
      (Measure.pi fun _ : Fin k ↦ unif K 0 e) (matN K k ⁻¹' {m}) * vol1 K e z ^ k := by
  have := isProb_unif hK (x := 0) (y := e) (by simpa [Lt] using he)
  obtain ⟨c, hc⟩ := hF
  have hsum := factor_sum hK hn he hc
  set μ := unif K 0 e with hμ
  have hmk := measurable_matN K k
  have hS : MeasurableSet (matN K k ⁻¹' {m}) := hmk (measurableSet_singleton m)
  set A := matN K k ⁻¹' {m} with hA
  have hU : ∀ (n : ℕ) z, MeasurableSet (Up K n z) := measurableSet_Up K
  let S1 : Set (Fin (k + (k + r)) × Fin (k + (k + r)) → Prop) :=
    {M | (fun ij : Fin k × Fin k ↦ M (Fin.castAdd _ ij.1, Fin.castAdd _ ij.2)) = m}
  let S2 : Set (Fin (k + (k + r)) × Fin (k + (k + r)) → Prop) :=
    {M | (fun ij : Fin k × Fin k ↦
      M (Fin.natAdd k (Fin.castAdd r ij.1), Fin.natAdd k (Fin.castAdd r ij.2))) = m}
  -- three instances of the factorization
  have i0 := hsum univ
  have i1 := hsum S1
  have i2 := hsum (S1 ∩ S2)
  simp only [preimage_univ, inter_univ, measure_univ, mul_one] at i0
  have up_split : ∀ (a b : ℕ) z (q : Fin (a + b) → E), q ∈ Up K (a + b) z ↔
      (fun i ↦ q (Fin.castAdd b i)) ∈ Up K a z ∧ (fun i ↦ q (Fin.natAdd a i)) ∈ Up K b z := by
    intro a b z q
    constructor
    · exact fun h ↦ ⟨fun i ↦ h _, fun i ↦ h _⟩
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun i ↦ h1 i) (fun i ↦ h2 i) i
  have e0 : ∀ z, (Measure.pi fun _ : Fin (k + (k + r)) ↦ μ) (Up K (k + (k + r)) z) =
      vol1 K e z ^ (k + (k + r)) := pi_Up hK he _
  have e1 : ∀ z, (Measure.pi fun _ : Fin (k + (k + r)) ↦ μ)
      (Up K (k + (k + r)) z ∩ matN K (k + (k + r)) ⁻¹' S1) =
      (Measure.pi fun _ : Fin k ↦ μ) (Up K k z ∩ A) * vol1 K e z ^ (k + r) := by
    intro z
    rw [← pi_Up hK he (k + r) z, ← pi_split μ ((hU k z).inter hS) (hU (k + r) z)]
    congr 1
    ext q
    rw [mem_inter_iff, up_split]
    exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have e2 : ∀ z, (Measure.pi fun _ : Fin (k + (k + r)) ↦ μ)
      (Up K (k + (k + r)) z ∩ matN K (k + (k + r)) ⁻¹' (S1 ∩ S2)) =
      (Measure.pi fun _ : Fin k ↦ μ) (Up K k z ∩ A) *
        ((Measure.pi fun _ : Fin k ↦ μ) (Up K k z ∩ A) * vol1 K e z ^ r) := by
    intro z
    have hB : MeasurableSet {q : Fin (k + r) → E | (fun i ↦ q (Fin.castAdd r i)) ∈ Up K k z ∩ A ∧
        (fun i ↦ q (Fin.natAdd k i)) ∈ Up K r z} :=
      (((hU k z).inter hS).preimage (f := fun (q : Fin (k + r) → E) i ↦ q (Fin.castAdd r i))
        (by fun_prop)).inter
      ((hU r z).preimage (f := fun (q : Fin (k + r) → E) i ↦ q (Fin.natAdd k i)) (by fun_prop))
    rw [← pi_Up hK he r z, ← pi_split μ ((hU k z).inter hS) (hU r z),
      ← pi_split μ ((hU k z).inter hS) hB]
    congr 1
    ext q
    rw [mem_inter_iff, up_split, up_split k r z]
    exact ⟨fun h ↦ ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2.1, h.2.2⟩, h.1.2.2⟩,
      fun h ↦ ⟨⟨h.1.1, h.2.1.1, h.2.2⟩, h.1.2, h.2.1.2⟩⟩
  have p1 : (Measure.pi fun _ : Fin (k + (k + r)) ↦ μ) (matN K (k + (k + r)) ⁻¹' S1) =
      (Measure.pi fun _ : Fin k ↦ μ) A := by
    have := pi_split μ (b := k + r) hS MeasurableSet.univ
    rw [measure_univ, mul_one] at this
    rw [← this]; congr 1; ext q
    exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
  have p2 : (Measure.pi fun _ : Fin (k + (k + r)) ↦ μ) (matN K (k + (k + r)) ⁻¹' (S1 ∩ S2)) =
      (Measure.pi fun _ : Fin k ↦ μ) A * (Measure.pi fun _ : Fin k ↦ μ) A := by
    have h1 := pi_split μ (b := r) hS MeasurableSet.univ
    rw [measure_univ, mul_one] at h1
    have hB : MeasurableSet {q : Fin (k + r) → E | (fun i ↦ q (Fin.castAdd r i)) ∈ A ∧
        (fun i ↦ q (Fin.natAdd k i)) ∈ (univ : Set (Fin r → E))} :=
      (hS.preimage (f := fun (q : Fin (k + r) → E) i ↦ q (Fin.castAdd r i))
        (by fun_prop)).inter MeasurableSet.univ
    nth_rewrite 2 [← h1]
    rw [← pi_split μ hS hB]; congr 1; ext q
    exact ⟨fun h ↦ ⟨h.1, h.2, trivial⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
  simp only [e0] at i0
  simp only [e1, p1] at i1
  simp only [e2, p2] at i2
  -- real-valued version
  have mf : Measurable fun z ↦ (Measure.pi fun _ : Fin k ↦ μ) (Up K k z ∩ A) :=
    measurable_Up_inter μ K hS
  have mv : Measurable fun z ↦ vol1 K e z := by
    have h := measurable_measure_prodMk_left (ν := μ)
      (measurableSet_lt K (measurable_fst (α := E) (β := E)) measurable_snd)
    exact h
  set f : E → ℝ≥0∞ := fun z ↦ (Measure.pi fun _ : Fin k ↦ μ) (Up K k z ∩ A)
  set P := (Measure.pi fun _ : Fin k ↦ μ) A
  have f1 : ∀ z, f z ≤ 1 := fun z ↦ prob_le_one
  have v1 : ∀ z, vol1 K e z ≤ 1 := fun z ↦ prob_le_one
  have ft : ∀ z, f z ≠ ∞ := fun z ↦ ((f1 z).trans_lt ENNReal.one_lt_top).ne
  have vt : ∀ z, vol1 K e z ≠ ∞ := fun z ↦ ((v1 z).trans_lt ENNReal.one_lt_top).ne
  have Pt : P ≠ ∞ := measure_ne_top _ _
  have conv : ∀ {h : E → ℝ≥0∞} {C : ℝ≥0∞}, Measurable h → (∀ z, h z ≤ 1) → ∫⁻ z, h z ∂μ = C →
      Integrable (fun z ↦ (h z).toReal) μ ∧ ∫ z, (h z).toReal ∂μ = C.toReal := by
    intro h C hm h1 hC
    refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable ?_, ?_⟩
    · refine ((lintegral_mono h1).trans_lt ?_).ne
      simp
    · rw [integral_toReal hm.aemeasurable
        (Eventually.of_forall fun z ↦ (h1 z).trans_lt ENNReal.one_lt_top), hC]
  obtain ⟨j0, k0⟩ := conv (mv.pow_const _) (fun z ↦ pow_le_one (v1 z) _) i0
  obtain ⟨j1, k1⟩ := conv (h := fun z ↦ f z * vol1 K e z ^ (k + r)) (mf.mul (mv.pow_const _))
    (fun z ↦ mul_le_one (f1 z) (pow_le_one (v1 z) _)) i1
  obtain ⟨j2, k2⟩ := conv (h := fun z ↦ f z * (f z * vol1 K e z ^ r)) (mf.mul (mf.mul (mv.pow_const _)))
    (fun z ↦ mul_le_one (f1 z) (mul_le_one (f1 z) (pow_le_one (v1 z) _))) i2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] at j0 j1 j2 k0 k1 k2
  have hae := variance_zero μ (fun z ↦ (f z).toReal) (fun z ↦ (vol1 K e z).toReal) P.toReal c k r
    (fun z ↦ ENNReal.toReal_nonneg) j0 j1 j2 k0 k1 (by rw [k2])
  filter_upwards [hae, ae_cond_mem (hK.isOpen_ivl 0 e).measurableSet] with z hz hzI
  have hv : 0 < (vol1 K e z).toReal := ENNReal.toReal_pos (vol1_ne_zero hK hzI) (vt z)
  have h1 : (f z).toReal - P.toReal * (vol1 K e z).toReal ^ k = 0 := by
    simpa [hv.ne'] using hz
  rw [← ENNReal.toReal_eq_toReal_iff' (ft z) (ENNReal.mul_ne_top Pt (ENNReal.pow_ne_top (vt z))),
    ENNReal.toReal_mul, ENNReal.toReal_pow]
  linarith

end Kaneko
