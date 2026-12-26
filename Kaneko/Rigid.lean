module

public import Kaneko.Cone

/-!
# Rigidity (Section 3)

An order isomorphism that multiplies the volumes of intervals by a constant is affine.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory Set Module Filter Topology
open scoped Pointwise ENNReal

namespace Kaneko

section Linear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- An additive, positively homogeneous map on an open convex cone is the restriction of a linear
map. -/
theorem exists_linear_of_cone {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U) (hsm : ∀ t : ℝ, 0 < t → ∀ x ∈ U, t • x ∈ U)
    {f : E → F} (fadd : ∀ x ∈ U, ∀ y ∈ U, f (x + y) = f x + f y)
    (fsm : ∀ t : ℝ, 0 < t → ∀ x ∈ U, f (t • x) = t • f x) :
    ∃ T : E →ₗ[ℝ] F, ∀ x ∈ U, T x = f x := by
  classical
  obtain ⟨e, he⟩ := hne
  -- every vector is moved into `U` by a large multiple of `e`
  have hN : ∀ v : E, ∃ N : ℝ, 0 < N ∧ v + N • e ∈ U := by
    intro v
    have hc : Tendsto (fun t : ℝ ↦ e + t • v) (𝓝[>] 0) (𝓝 e) := by
      have : Tendsto (fun t : ℝ ↦ e + t • v) (𝓝 0) (𝓝 (e + (0 : ℝ) • v)) := by
        apply Continuous.tendsto; fun_prop
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((hc.eventually (hU.mem_nhds he)).and self_mem_nhdsWithin).exists
    have ht0 : 0 < t := ht0
    refine ⟨t⁻¹, by positivity, ?_⟩
    have := hsm t⁻¹ (by positivity) _ ht
    convert this using 1
    rw [smul_add, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul, add_comm]
  choose N hN0 hN using hN
  let T : E → F := fun v ↦ f (v + N v • e) - N v • f e
  -- independence of the multiple
  have key : ∀ v : E, ∀ M : ℝ, 0 < M → v + M • e ∈ U → T v = f (v + M • e) - M • f e := by
    intro v M hM hv
    have h1 := fadd _ (hN v) _ (hsm M hM e he)
    have h2 := fadd _ hv _ (hsm _ (hN0 v) e he)
    rw [fsm M hM e he] at h1
    rw [fsm _ (hN0 v) e he] at h2
    have h3 : v + N v • e + M • e = v + M • e + N v • e := by abel
    rw [h3, h2] at h1
    simp only [T]
    rw [sub_eq_sub_iff_add_eq_add]
    exact h1.symm
  have Tadd : ∀ v w, T (v + w) = T v + T w := by
    intro v w
    have h1 : v + w + (N v + N w) • e = (v + N v • e) + (w + N w • e) := by module
    rw [key (v + w) (N v + N w) (add_pos (hN0 v) (hN0 w))
      (by rw [h1]; exact hadd _ (hN v) _ (hN w)), h1, fadd _ (hN v) _ (hN w)]
    simp only [T]; module
  have Tpos : ∀ t : ℝ, 0 < t → ∀ v, T (t • v) = t • T v := by
    intro t ht v
    have h1 : t • v + (t * N v) • e = t • (v + N v • e) := by module
    rw [key (t • v) (t * N v) (mul_pos ht (hN0 v)) (by rw [h1]; exact hsm t ht _ (hN v)), h1,
      fsm t ht _ (hN v)]
    simp only [T]; module
  have T0 : T 0 = 0 := by have := Tadd 0 0; simpa using this
  have Tneg : ∀ v, T (-v) = -T v := by
    intro v
    have := Tadd v (-v)
    rw [add_neg_cancel, T0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  refine ⟨⟨⟨T, Tadd⟩, ?_⟩, ?_⟩
  · intro t v
    rcases lt_trichotomy t 0 with h | h | h
    · have h1 := Tpos (-t) (neg_pos.2 h) v
      have h2 := Tneg (t • v)
      rw [neg_smul, h2, neg_smul] at h1
      exact neg_injective h1
    · subst h; simp [T0]
    · exact Tpos t h v
  · intro x hx
    change T x = f x
    rw [key x 1 one_pos (hadd _ hx _ (hsm 1 one_pos e he)), fadd _ hx _ (hsm 1 one_pos e he),
      fsm 1 one_pos e he, add_sub_cancel_right]

end Linear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
variable {K : Set E} {K' : Set F}

/-- An order isomorphism between open intervals that multiplies the volumes of intervals by `κ`. -/
structure IsIso (K : Set E) (K' : Set F) (x y : E) (x' y' : F) (κ : ℝ) (φ : E → F) : Prop where
  bij : BijOn φ (Ivl K x y) (Ivl K' x' y')
  lt_iff : ∀ p ∈ Ivl K x y, ∀ q ∈ Ivl K x y, Lt K p q ↔ Lt K' (φ p) (φ q)
  vol : ∀ p ∈ Ivl K x y, ∀ q ∈ Ivl K x y, Lt K p q →
    volume.real (Ivl K' (φ p) (φ q)) = κ * volume.real (Ivl K p q)

namespace IsCone

theorem ivl_subset (hK : IsCone K) {x y p q : E} (hp : p ∈ Ivl K x y) (hq : q ∈ Ivl K x y) :
    Ivl K p q ⊆ Ivl K x y := fun _ h ↦ ⟨hK.lt_trans hp.1 h.1, hK.lt_trans h.2 hq.2⟩

theorem volume_real_ivl (hK : IsCone K) (p q : E) : volume.real (Ivl K p q) = V K (q - p) := by
  rw [measureReal_def, hK.volume_ivl]; rfl

theorem L_pow (hn : finrank ℝ E ≠ 0) (z : E) : L K z ^ finrank ℝ E = V K z :=
  Real.rpow_inv_natCast_pow measureReal_nonneg hn

end IsCone

namespace IsIso

variable {x y : E} {x' y' : F} {κ : ℝ} {φ : E → F}

theorem V_eq (hK : IsCone K) (hK' : IsCone K') (h : IsIso K K' x y x' y' κ φ) {p q : E}
    (hp : p ∈ Ivl K x y) (hq : q ∈ Ivl K x y) (hpq : Lt K p q) :
    V K' (φ q - φ p) = κ * V K (q - p) := by
  rw [← hK'.volume_real_ivl, ← hK.volume_real_ivl]; exact h.vol p hp q hq hpq

theorem κ_pos (hK : IsCone K) (hK' : IsCone K') (h : IsIso K K' x y x' y' κ φ) {p q : E}
    (hp : p ∈ Ivl K x y) (hq : q ∈ Ivl K x y) (hpq : Lt K p q) : 0 < κ := by
  have h1 := h.V_eq hK hK' hp hq hpq
  have h2 := hK'.V_pos ((h.lt_iff p hp q hq).1 hpq)
  have h3 := hK.V_pos hpq
  rw [h1] at h2
  exact (pos_iff_pos_of_mul_pos h2).2 h3

/-- Midpoints force the dimensions to be equal. -/
theorem finrank_le (hK : IsCone K) (hK' : IsCone K') (h : IsIso K K' x y x' y' κ φ)
    (hxy : Lt K x y) (hn' : finrank ℝ F ≠ 0) :
    finrank ℝ F ≤ finrank ℝ E := by
  obtain ⟨p, hp⟩ := hK.ivl_nonempty hxy
  obtain ⟨q, hq⟩ := hK.ivl_nonempty hp.2
  have hqI : q ∈ Ivl K x y := ⟨hK.lt_trans hp.1 hq.1, hq.2⟩
  have hpq : Lt K p q := hq.1
  set r := p + (1 / 2 : ℝ) • (q - p)
  have hr : r ∈ Ivl K p q := hK.mid_mem hpq (by norm_num) (by norm_num)
  have hrI := hK.ivl_subset hp hqI hr
  have e1 : r - p = (1 / 2 : ℝ) • (q - p) := by simp [r]
  have e2 : q - r = (1 / 2 : ℝ) • (q - p) := by simp only [r]; module
  have v1 := h.V_eq hK hK' hp hrI hr.1
  have v2 := h.V_eq hK hK' hrI hqI hr.2
  have v0 := h.V_eq hK hK' hp hqI hpq
  rw [e1, hK.V_smul (by norm_num)] at v1
  rw [e2, hK.V_smul (by norm_num)] at v2
  have a0 : 0 < V K' (φ q - φ p) := hK'.V_pos ((h.lt_iff _ hp _ hqI).1 hpq)
  have hsum := hK'.L_add_le hn' (interior_subset ((h.lt_iff _ hp _ hrI).1 hr.1))
    (interior_subset ((h.lt_iff _ hrI _ hqI).1 hr.2))
  rw [show φ r - φ p + (φ q - φ r) = φ q - φ p by abel] at hsum
  have hL : L K' (φ r - φ p) = L K' (φ q - φ r) := by unfold L; rw [v1, v2]
  rw [← hL] at hsum
  have h2 : L K' (φ r - φ p) ≤ (1 / 2) * L K' (φ q - φ p) := by linarith
  have h3 := pow_le_pow_left₀ (hK'.L_pos ((h.lt_iff _ hp _ hrI).1 hr.1)).le h2 (finrank ℝ F)
  rw [mul_pow, IsCone.L_pow hn', IsCone.L_pow hn', v1,
    show κ * ((1 / 2) ^ finrank ℝ E * V K (q - p)) = (1 / 2) ^ finrank ℝ E * (κ * V K (q - p)) by ring,
    ← v0] at h3
  have h4 := le_of_mul_le_mul_right h3 a0
  exact (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).1 h4

/-- Step 2 of Section 3: `φ` is affine along increasing segments. -/
theorem segment (hK : IsCone K) (hK' : IsCone K') (h : IsIso K K' x y x' y' κ φ)
    (hd : finrank ℝ E = finrank ℝ F) (hn : finrank ℝ E ≠ 0) {p q : E}
    (hp : p ∈ Ivl K x y) (hq : q ∈ Ivl K x y) (hpq : Lt K p q) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    φ (p + s • (q - p)) = φ p + s • (φ q - φ p) := by
  set r := p + s • (q - p)
  have hr : r ∈ Ivl K p q := hK.mid_mem hpq h0 h1
  have hrI := hK.ivl_subset hp hq hr
  have e1 : r - p = s • (q - p) := by simp [r]
  have e2 : q - r = (1 - s) • (q - p) := by simp only [r]; module
  have hκ := (h.κ_pos hK hK' hp hq hpq).le
  have hL : ∀ {a b : E}, a ∈ Ivl K x y → b ∈ Ivl K x y → Lt K a b →
      L K' (φ b - φ a) = κ ^ ((finrank ℝ E : ℝ)⁻¹) * L K (b - a) := by
    intro a b ha hb hab
    have hV : 0 ≤ V K (b - a) := measureReal_nonneg
    unfold L
    rw [h.V_eq hK hK' ha hb hab, ← hd, Real.mul_rpow hκ hV]
  have l0 := hL hp hq hpq
  have l1 := hL hp hrI hr.1
  have l2 := hL hrI hq hr.2
  rw [e1, hK.L_smul hn h0] at l1
  rw [e2, hK.L_smul hn (by linarith)] at l2
  have i1 := (h.lt_iff _ hp _ hrI).1 hr.1
  have i2 := (h.lt_iff _ hrI _ hq).1 hr.2
  have hsum : L K' ((φ r - φ p) + (φ q - φ r)) ≤ L K' (φ r - φ p) + L K' (φ q - φ r) := by
    rw [show φ r - φ p + (φ q - φ r) = φ q - φ p by abel, l0, l1, l2]
    apply le_of_eq; ring
  obtain ⟨t, ht, e⟩ := hK'.eq_smul_of_L_add i1 i2 hsum
  have l3 : L K' (φ q - φ r) = t * L K' (φ r - φ p) := by rw [e, hK'.L_smul (hd ▸ hn) ht]
  have hLp := hK.L_pos hpq
  have hκ' := h.κ_pos hK hK' hp hq hpq
  have hc : 0 < κ ^ ((finrank ℝ E : ℝ)⁻¹) * L K (q - p) := by positivity
  have h5 : 1 - s = t * s := by
    rw [l1, l2] at l3
    apply mul_right_cancel₀ hc.ne'
    linarith
  have h6 : φ q - φ p = (1 + t) • (φ r - φ p) := by
    rw [add_smul, one_smul, ← e]; abel
  rw [h6, smul_smul, show s * (1 + t) = 1 by linarith, one_smul]; abel

/-- Step 3 of Section 3: `φ` is the restriction of an affine map. -/
theorem affine (hK : IsCone K) (hK' : IsCone K') (h : IsIso K K' x y x' y' κ φ)
    (hd : finrank ℝ E = finrank ℝ F) (hn : finrank ℝ E ≠ 0) (hxy : Lt K x y) :
    ∃ T : E →ₗ[ℝ] F, ∃ b : F, ∀ p ∈ Ivl K x y, φ p = T p + b := by
  classical
  have hI := hK.isOpen_ivl x y
  obtain ⟨a, ha⟩ := hK.ivl_nonempty hxy
  let ψ : E → F := fun u ↦ φ (a + u) - φ a
  have hlt : ∀ {u : E}, u ∈ interior K → Lt K a (a + u) := fun hu ↦ by simpa [Lt] using hu
  -- homogeneity of `ψ`
  have hom : ∀ u ∈ interior K, a + u ∈ Ivl K x y → ∀ s : ℝ, 0 < s → s < 1 → ψ (s • u) = s • ψ u := by
    intro u hu hau s h0 h1
    have := h.segment hK hK' hd hn ha hau (hlt hu) h0 h1
    rw [add_sub_cancel_left] at this
    simp only [ψ, this]; abel
  -- smallness
  have small : ∀ u : E, ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → a + t • u ∈ Ivl K x y := by
    intro u
    have hc : Tendsto (fun t : ℝ ↦ a + t • u) (𝓝 0) (𝓝 a) := by
      have : Tendsto (fun t : ℝ ↦ a + t • u) (𝓝 0) (𝓝 (a + (0 : ℝ) • u)) := by
        apply Continuous.tendsto; fun_prop
      simpa using this
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (hI.mem_nhds ha))
    exact ⟨δ, hδ, fun t h0 h1 ↦ hb (by simpa [abs_of_pos h0] using h1)⟩
  -- local additivity of `ψ`
  have addi : ∀ u ∈ interior K, ∀ v ∈ interior K, a + ((2 : ℝ) • u + (2 : ℝ) • v) ∈ Ivl K x y →
      ψ (u + v) = ψ u + ψ v := by
    intro u hu v hv huv
    have hmem : ∀ w ∈ interior K, (2 : ℝ) • u + (2 : ℝ) • v - w ∈ interior K →
        a + w ∈ Ivl K x y := by
      intro w hw hw'
      refine ⟨hK.lt_trans ha.1 (hlt hw), hK.lt_trans ?_ huv.2⟩
      unfold Lt; convert hw' using 1; abel
    have mu := hmem u hu (by
      convert hK.int_add hu (interior_subset (hK.int_smul two_pos hv)) using 1; module)
    have mv := hmem v hv (by
      convert hK.int_add hv (interior_subset (hK.int_smul two_pos hu)) using 1; module)
    have muv := hmem (u + v) (hK.int_add hu (interior_subset hv)) (by
      convert hK.int_add hu (interior_subset hv) using 1; module)
    have h2v : (2 : ℝ) • u + v ∈ interior K :=
      hK.int_add (hK.int_smul two_pos hu) (interior_subset hv)
    have m2 := hmem ((2 : ℝ) • u + v) h2v (by convert hv using 1; module)
    -- segment from `u` to `u + v`, at its midpoint
    have s1 := h.segment hK hK' hd hn mu muv (by unfold Lt; convert hv using 1; abel)
      (s := 1 / 2) (by norm_num) (by norm_num)
    -- segment from `v` to `2u + v`, at its midpoint
    have s2 := h.segment hK hK' hd hn mv m2 (by
      unfold Lt; convert hK.int_smul two_pos hu using 1; abel)
      (s := 1 / 2) (by norm_num) (by norm_num)
    have s3 := hom _ h2v m2 (1 / 2) (by norm_num) (by norm_num)
    have e1 : a + u + (1 / 2 : ℝ) • (a + (u + v) - (a + u)) = a + (1 / 2 : ℝ) • ((2 : ℝ) • u + v) := by
      module
    have e2 : a + v + (1 / 2 : ℝ) • (a + ((2 : ℝ) • u + v) - (a + v)) = a + (u + v) := by module
    rw [e1] at s1
    rw [e2] at s2
    simp only [ψ] at s3 ⊢
    rw [s1] at s3
    rw [s2]
    have s4 : φ (a + ((2 : ℝ) • u + v)) = φ a + (2 : ℝ) • (φ (a + u) + (1 / 2 : ℝ) • (φ (a + (u + v)) - φ (a + u)) - φ a) := by
      rw [s3]; module
    rw [s2] at s4
    have s5 : (1 / 2 : ℝ) • φ (a + ((2 : ℝ) • u + v)) =
        (1 / 2 : ℝ) • (φ a + (2 : ℝ) • (φ (a + u) + (1 / 2 : ℝ) • (φ (a + v) + (1 / 2 : ℝ) •
          (φ (a + ((2 : ℝ) • u + v)) - φ (a + v)) - φ (a + u)) - φ a)) := by rw [← s4]
    have s6 : φ (a + ((2 : ℝ) • u + v)) = (2 : ℝ) • φ (a + u) + φ (a + v) - (2 : ℝ) • φ a := by
      have := congrArg (fun z ↦ (4 : ℝ) • z - φ (a + ((2 : ℝ) • u + v))) s5
      calc φ (a + ((2 : ℝ) • u + v)) = (4 : ℝ) • ((1 / 2 : ℝ) • φ (a + ((2 : ℝ) • u + v))) -
            φ (a + ((2 : ℝ) • u + v)) := by module
        _ = _ := this
        _ = _ := by module
    rw [s6]; module
  -- the homogeneous extension
  choose! δ hδ0 hδ using small
  let τ : E → ℝ := fun u ↦ min (δ u / 2) 1
  have τ0 : ∀ u, 0 < τ u := fun u ↦ lt_min (half_pos (hδ0 u)) one_pos
  let Ψ : E → F := fun u ↦ (τ u)⁻¹ • ψ (τ u • u)
  have mem_τ : ∀ u, a + τ u • u ∈ Ivl K x y := fun u ↦
    hδ u _ (τ0 u) ((min_le_left _ _).trans_lt (half_lt_self (hδ0 u)))
  have keyΨ : ∀ u ∈ interior K, ∀ t : ℝ, 0 < t → a + t • u ∈ Ivl K x y → ψ (t • u) = t • Ψ u := by
    intro u hu t ht hm
    have H : ∀ {s t : ℝ}, 0 < s → s < t → a + t • u ∈ Ivl K x y →
        s⁻¹ • ψ (s • u) = t⁻¹ • ψ (t • u) := by
      intro s t hs hst hm
      have ht := hs.trans hst
      have := hom (t • u) (hK.int_smul ht hu) hm (s / t) (by positivity) ((div_lt_one ht).2 hst)
      rw [smul_smul, div_mul_cancel₀ _ ht.ne'] at this
      rw [this, smul_smul]; congr 1; field_simp
    have : Ψ u = t⁻¹ • ψ (t • u) := by
      rcases lt_trichotomy (τ u) t with h1 | h1 | h1
      · exact H (τ0 u) h1 hm
      · simp only [Ψ, h1]
      · exact (H ht h1 (mem_τ u)).symm
    rw [this, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  obtain ⟨T, hT⟩ := exists_linear_of_cone (U := interior K) (f := Ψ) isOpen_interior hK.solid
    (fun u hu v hv ↦ hK.int_add hu (interior_subset hv)) (fun t ht u hu ↦ hK.int_smul ht hu)
    (by
      intro u hu v hv
      set w := (2 : ℝ) • u + (2 : ℝ) • v
      have hw : w ∈ interior K :=
        hK.int_add (hK.int_smul two_pos hu) (interior_subset (hK.int_smul two_pos hv))
      set t := min (τ w) (min (τ (u + v)) (min (τ u) (τ v)))
      have ht : 0 < t := lt_min (τ0 _) (lt_min (τ0 _) (lt_min (τ0 _) (τ0 _)))
      have hle : ∀ z, t ≤ τ z → a + t • z ∈ Ivl K x y := fun z hz ↦
        hδ z _ ht (hz.trans_lt ((min_le_left _ _).trans_lt (half_lt_self (hδ0 z))))
      have m1 := hle w (min_le_left _ _)
      have m2 := hle (u + v) ((min_le_right _ _).trans (min_le_left _ _))
      have m3 := hle u ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have m4 := hle v ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have k := addi (t • u) (hK.int_smul ht hu) (t • v) (hK.int_smul ht hv) (by
        convert m1 using 2; simp only [w]; module)
      rw [← smul_add, keyΨ _ (hK.int_add hu (interior_subset hv)) t ht m2, keyΨ u hu t ht m3,
        keyΨ v hv t ht m4, ← smul_add] at k
      exact smul_right_injective _ ht.ne' k)
    (by
      intro s hs u hu
      have hsu := hK.int_smul hs hu
      have k := keyΨ (s • u) hsu _ (τ0 (s • u)) (mem_τ _)
      have m := mem_τ (s • u)
      rw [smul_smul] at k m
      rw [keyΨ u hu _ (mul_pos (τ0 _) hs) m, mul_smul] at k
      exact (smul_right_injective _ (τ0 (s • u)).ne' k).symm)
  -- `φ` is affine above `a`
  have above : ∀ q ∈ Ivl K x y, Lt K a q → φ q = T q + (φ a - T a) := by
    intro q hq haq
    have k := keyΨ (q - a) haq 1 one_pos (by simpa using hq)
    rw [one_smul, one_smul, ← hT _ haq, map_sub] at k
    simp only [ψ, add_sub_cancel] at k
    rw [sub_eq_iff_eq_add.1 k]; abel
  refine ⟨T, φ a - T a, fun p hp ↦ ?_⟩
  -- a point `q` above `a` and `p`
  obtain ⟨q, hq, haq, hpq⟩ : ∃ q ∈ Ivl K x y, Lt K a q ∧ Lt K p q := by
    have hc : Tendsto (fun s : ℝ ↦ x + s • (y - x)) (𝓝[<] 1) (𝓝 y) := by
      have : Tendsto (fun s : ℝ ↦ x + s • (y - x)) (𝓝 1) (𝓝 (x + (1 : ℝ) • (y - x))) := by
        apply Continuous.tendsto; fun_prop
      rw [one_smul, add_sub_cancel] at this
      exact this.mono_left nhdsWithin_le_nhds
    have o : ∀ c : E, IsOpen {z | Lt K c z} := fun c ↦
      isOpen_interior.preimage (by fun_prop : Continuous fun u : E ↦ u - c)
    have e1 := hc.eventually ((o a).mem_nhds ha.2)
    have e2 := hc.eventually ((o p).mem_nhds hp.2)
    have e3 : ∀ᶠ s : ℝ in 𝓝[<] 1, s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
    obtain ⟨s, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
    exact ⟨_, hK.mid_mem hxy h3.1 h3.2, h1, h2⟩
  -- a point of the segment from `p` to `q` above `a`
  obtain ⟨s, h0, h1, has⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ Lt K a (p + s • (q - p)) := by
    have hc : Tendsto (fun s : ℝ ↦ p + s • (q - p)) (𝓝[<] 1) (𝓝 q) := by
      have : Tendsto (fun s : ℝ ↦ p + s • (q - p)) (𝓝 1) (𝓝 (p + (1 : ℝ) • (q - p))) := by
        apply Continuous.tendsto; fun_prop
      rw [one_smul, add_sub_cancel] at this
      exact this.mono_left nhdsWithin_le_nhds
    have o : IsOpen {z | Lt K a z} :=
      isOpen_interior.preimage (by fun_prop : Continuous fun u : E ↦ u - a)
    have e3 : ∀ᶠ s : ℝ in 𝓝[<] 1, s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
    obtain ⟨s, h1, h2⟩ := ((hc.eventually (o.mem_nhds haq)).and e3).exists
    exact ⟨s, h2.1, h2.2, h1⟩
  have hr := hK.ivl_subset hp hq (hK.mid_mem hpq h0 h1)
  have k1 := h.segment hK hK' hd hn hp hq hpq h0 h1
  rw [above _ hr has, above q hq haq] at k1
  simp only [map_add, map_smul, map_sub] at k1
  have h2 : (1 - s) • φ p = (1 - s) • (T p + (φ a - T a)) := by
    have := sub_eq_zero.2 k1
    rw [← sub_eq_zero, ← neg_eq_zero, ← this]; module
  exact smul_right_injective _ (sub_pos.2 h1).ne' h2

/-- The inverse of an isomorphism. -/
theorem symm (hK : IsCone K) (hK' : IsCone K') (h : IsIso K K' x y x' y' κ φ) (hxy : Lt K x y) :
    ∃ χ : F → E, IsIso K' K x' y' x y κ⁻¹ χ := by
  classical
  have hκ : 0 < κ := by
    obtain ⟨p, hp⟩ := hK.ivl_nonempty hxy
    obtain ⟨q, hq⟩ := hK.ivl_nonempty hp.2
    exact h.κ_pos hK hK' hp ⟨hK.lt_trans hp.1 hq.1, hq.2⟩ hq.1
  have hinv := h.bij.invOn_invFunOn
  have hb := h.bij.symm hinv.symm
  refine ⟨Function.invFunOn φ (Ivl K x y), hb, ?_, ?_⟩
  · intro p hp q hq
    rw [h.lt_iff _ (hb.mapsTo hp) _ (hb.mapsTo hq), hinv.2 hp, hinv.2 hq]
  · intro p hp q hq hpq
    have h1 := h.vol _ (hb.mapsTo hp) _ (hb.mapsTo hq)
      (by rwa [h.lt_iff _ (hb.mapsTo hp) _ (hb.mapsTo hq), hinv.2 hp, hinv.2 hq])
    rw [hinv.2 hp, hinv.2 hq] at h1
    rw [h1, inv_mul_cancel_left₀ hκ.ne']

theorem lt_image (hK : IsCone K) (hK' : IsCone K') (h : IsIso K K' x y x' y' κ φ)
    (hxy : Lt K x y) : Lt K' x' y' := by
  obtain ⟨p, hp⟩ := hK.ivl_nonempty hxy
  exact hK'.lt_trans (h.bij.mapsTo hp).1 (h.bij.mapsTo hp).2

theorem finrank_eq (hK : IsCone K) (hK' : IsCone K') (h : IsIso K K' x y x' y' κ φ)
    (hxy : Lt K x y) (hn : finrank ℝ E ≠ 0) (hn' : finrank ℝ F ≠ 0) :
    finrank ℝ E = finrank ℝ F := by
  obtain ⟨χ, hχ⟩ := h.symm hK hK' hxy
  exact le_antisymm (hχ.finrank_le hK' hK (h.lt_image hK hK' hxy) hn)
    (h.finrank_le hK hK' hxy hn')

end IsIso

theorem IsCone.closure_interior {K : Set E} (hK : IsCone K) : closure (interior K) = K := by
  rw [hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.solid, hK.closed.closure_eq]

/-- If `c + s • u - d ∈ K` for all small `s > 0`, then `c - d ∈ K`. -/
theorem IsCone.limit_mem {K : Set E} (hK : IsCone K) {c u : E}
    (h : ∀ s : ℝ, 0 < s → s < 1 → c + s • u ∈ K) : c ∈ K := by
  have hc : Tendsto (fun s : ℝ ↦ c + s • u) (𝓝[>] 0) (𝓝 c) := by
    have : Tendsto (fun s : ℝ ↦ c + s • u) (𝓝 0) (𝓝 (c + (0 : ℝ) • u)) := by
      apply Continuous.tendsto; fun_prop
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hK.closed.mem_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with s hs using h s hs.1 hs.2

/-- **Rigidity (Theorem 1.5).** An order isomorphism between open intervals of two cones that
multiplies the volume of intervals by a constant is affine, and its linear part maps one cone onto
the other. The dimensions are not assumed to be equal. -/
theorem rigidity {x y : E} {x' y' : F} {κ : ℝ} {φ : E → F} (hK : IsCone K) (hK' : IsCone K')
    (hn : finrank ℝ E ≠ 0) (hn' : finrank ℝ F ≠ 0) (hxy : Lt K x y)
    (h : IsIso K K' x y x' y' κ φ) :
    ∃ g : E ≃ₗ[ℝ] F, g '' K = K' ∧ g (y - x) = y' - x' ∧
      ∀ p ∈ Ivl K x y, φ p = x' + g (p - x) := by
  have hd := h.finrank_eq hK hK' hxy hn hn'
  obtain ⟨T, b, hT⟩ := h.affine hK hK' hd hn hxy
  have hI := hK.isOpen_ivl x y
  obtain ⟨a, ha⟩ := hK.ivl_nonempty hxy
  have small : ∀ u : E, ∃ t : ℝ, 0 < t ∧ a + t • u ∈ Ivl K x y := by
    intro u
    have hc : Tendsto (fun t : ℝ ↦ a + t • u) (𝓝[>] 0) (𝓝 a) := by
      have : Tendsto (fun t : ℝ ↦ a + t • u) (𝓝 0) (𝓝 (a + (0 : ℝ) • u)) := by
        apply Continuous.tendsto; fun_prop
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, h1, h2⟩ := ((hc.eventually (hI.mem_nhds ha)).and self_mem_nhdsWithin).exists
    exact ⟨t, h2, h1⟩
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    obtain ⟨t, ht, hm⟩ := small v
    have : φ (a + t • v) = φ a := by rw [hT _ hm, hT _ ha, map_add, map_smul, hv]; simp
    have := h.bij.injOn hm ha this
    have h2 : t • v = 0 := by simpa using this
    exact (smul_eq_zero.1 h2).resolve_left ht.ne'
  let g : E ≃ₗ[ℝ] F := LinearMap.linearEquivOfInjective T hinj hd
  have hg : ∀ v, g v = T v := fun v ↦ rfl
  have hint : ∀ v, v ∈ interior K ↔ g v ∈ interior K' := by
    intro v
    obtain ⟨t, ht, hm⟩ := small v
    have h1 := h.lt_iff _ ha _ hm
    have e1 : a + t • v - a = t • v := by abel
    have e2 : φ (a + t • v) - φ a = t • g v := by rw [hT _ hm, hT _ ha, map_add, map_smul, hg]; abel
    unfold Lt at h1
    rw [e1, e2] at h1
    constructor
    · intro hv
      have := hK'.int_smul (inv_pos.2 ht) (h1.1 (hK.int_smul ht hv))
      rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
    · intro hv
      have := hK.int_smul (inv_pos.2 ht) (h1.2 (hK'.int_smul ht hv))
      rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
  have himg : g '' interior K = interior K' := by
    ext w; constructor
    · rintro ⟨v, hv, rfl⟩; exact (hint v).1 hv
    · intro hw; exact ⟨g.symm w, (hint _).2 (by simpa using hw), by simp⟩
  have hKK : g '' K = K' := by
    have h1 := (g.toContinuousLinearEquiv.toHomeomorph).image_closure (interior K)
    have h2 : (g.toContinuousLinearEquiv.toHomeomorph : E → F) = g := rfl
    rwa [h2, himg, hK.closure_interior, hK'.closure_interior] at h1
  have hxy' := h.lt_image hK hK' hxy
  have hφ : ∀ p ∈ Ivl K x y, φ p = g p + b := hT
  -- the end `x`
  have hx : g x + b = x' := by
    have h1 : g x + b - x' ∈ K' := by
      refine hK'.limit_mem (u := g (y - x)) fun s h0 h1 ↦ interior_subset ?_
      have hm := hK.mid_mem hxy h0 h1
      have := (h.bij.mapsTo hm).1
      rw [hφ _ hm] at this
      unfold Lt at this
      convert this using 1
      rw [map_add, map_smul]; abel
    have h2 : -(g x + b - x') ∈ K' := by
      refine hK'.limit_mem (u := y' - x') fun s h0 h1 ↦ interior_subset ?_
      obtain ⟨p, hp, hpe⟩ := h.bij.surjOn (hK'.mid_mem hxy' h0 h1)
      have := (hint _).1 hp.1
      convert this using 1
      rw [hφ _ hp] at hpe
      rw [map_sub, eq_sub_of_add_eq hpe]; abel
    exact sub_eq_zero.1 (hK'.pointed _ h1 h2)
  have hy : g y + b = y' := by
    have h1 : y' - (g y + b) ∈ K' := by
      refine hK'.limit_mem (u := g (y - x)) fun s h0 h1 ↦ interior_subset ?_
      have hm := hK.mid_mem hxy (sub_pos.2 h1) (sub_lt_self 1 h0)
      have := (h.bij.mapsTo hm).2
      rw [hφ _ hm] at this
      unfold Lt at this
      convert this using 1
      simp only [map_add, map_smul, map_sub]; module
    have h2 : -(y' - (g y + b)) ∈ K' := by
      refine hK'.limit_mem (u := y' - x') fun s h0 h1 ↦ interior_subset ?_
      obtain ⟨p, hp, hpe⟩ := h.bij.surjOn (hK'.mid_mem hxy' (sub_pos.2 h1) (sub_lt_self 1 h0))
      have := (hint _).1 hp.2
      convert this using 1
      rw [hφ _ hp] at hpe
      rw [map_sub, eq_sub_of_add_eq hpe]; module
    exact (sub_eq_zero.1 (hK'.pointed _ h1 h2)).symm
  refine ⟨g, hKK, ?_, fun p hp ↦ ?_⟩
  · rw [map_sub, ← hx, ← hy]; abel
  · rw [hφ p hp, map_sub, ← hx]; abel

end Kaneko
