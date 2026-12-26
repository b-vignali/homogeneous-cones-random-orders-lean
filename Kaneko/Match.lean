module

public import Kaneko.Rigid

/-!
# Matching two sequences (Section 4)

Two dense sequences with the same order relations define an order isomorphism.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory Set Module Filter Topology
open scoped Pointwise ENNReal

namespace Kaneko

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
variable {K : Set E} {K' : Set F}

open Classical in
/-- The proportion of the first `n` terms of `ω` that lie in `S`. -/
noncomputable def freq {E : Type*} (ω : ℕ → E) (S : Set E) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, S.indicator (fun _ ↦ (1 : ℝ)) (ω k)) / n

/-- A sequence in `I(x, y)` that is dense and equidistributed on intervals. -/
structure Good (K : Set E) (x y : E) (ω : ℕ → E) : Prop where
  mem : ∀ k, ω k ∈ Ivl K x y
  dense : ∀ U : Set E, IsOpen U → (U ∩ Ivl K x y).Nonempty → ∃ k, ω k ∈ U
  freq : ∀ p ∈ Ivl K x y, ∀ q ∈ Ivl K x y, Lt K p q →
    Tendsto (freq ω (Ivl K p q)) atTop
      (𝓝 (volume.real (Ivl K p q) / volume.real (Ivl K x y)))

theorem freq_mono {E : Type*} (ω : ℕ → E) {S T : Set E} (h : S ⊆ T) (n : ℕ) :
    freq ω S n ≤ freq ω T n := by
  unfold freq
  gcongr with k _

/-- The points `p` and `r` have the same past in the two sequences. -/
def Rel (K : Set E) (K' : Set F) (ω : ℕ → E) (ω' : ℕ → F) (p : E) (r : F) : Prop :=
  ∀ k, Lt K (ω k) p ↔ Lt K' (ω' k) r

namespace Good

variable {x y : E} {ω : ℕ → E}

theorem between (hK : IsCone K) (h : Good K x y ω) {a b : E} (hab : Lt K a b)
    (hs : Ivl K a b ⊆ Ivl K x y) : ∃ k, ω k ∈ Ivl K a b := by
  refine h.dense _ (hK.isOpen_ivl a b) ?_
  rw [inter_eq_left.2 hs]; exact hK.ivl_nonempty hab

theorem past (hK : IsCone K) (h : Good K x y ω) {p : E} (hp : p ∈ Ivl K x y) :
    ∃ k, Lt K (ω k) p := by
  obtain ⟨k, hk⟩ := h.between hK hp.1 fun u hu ↦ ⟨hu.1, hK.lt_trans hu.2 hp.2⟩
  exact ⟨k, hk.2⟩

theorem future (hK : IsCone K) (h : Good K x y ω) {p : E} (hp : p ∈ Ivl K x y) :
    ∃ k, Lt K p (ω k) := by
  obtain ⟨k, hk⟩ := h.between hK hp.2 fun u hu ↦ ⟨hK.lt_trans hp.1 hu.1, hu.2⟩
  exact ⟨k, hk.1⟩

theorem mid (hK : IsCone K) (h : Good K x y ω) {p q : E} (hp : p ∈ Ivl K x y)
    (hq : q ∈ Ivl K x y) (hpq : Lt K p q) : ∃ k, Lt K p (ω k) ∧ Lt K (ω k) q :=
  h.between hK hpq (hK.ivl_subset hp hq)

/-- The past determines the order. -/
theorem sub_mem_of_past (hK : IsCone K) (h : Good K x y ω) {r r' : E} (hr : r ∈ Ivl K x y)
    (hs : ∀ k, Lt K (ω k) r → Lt K (ω k) r') : r' - r ∈ K := by
  refine hK.limit_mem (u := r - x) fun s h0 h1 ↦ interior_subset ?_
  set c := r - s • (r - x)
  have hc : c = x + (1 - s) • (r - x) := by simp only [c]; module
  have hm := hK.mid_mem hr.1 (sub_pos.2 h1) (sub_lt_self 1 h0)
  rw [← hc] at hm
  obtain ⟨k, hk⟩ := h.between hK hm.2 fun u hu ↦
    ⟨hK.lt_trans hm.1 hu.1, hK.lt_trans hu.2 hr.2⟩
  have := hK.lt_trans hk.1 (hs k hk.2)
  unfold Lt at this
  convert this using 1
  simp only [c]; abel

theorem tendsto_seq (h : Good K x y ω) {p : E} (hp : p ∈ Ivl K x y) :
    ∃ u : ℕ → ℕ, Tendsto (fun n ↦ ω (u n)) atTop (𝓝 p) := by
  have : ∀ n : ℕ, ∃ k, ω k ∈ Metric.ball p (1 / ((n : ℝ) + 1)) := fun n ↦
    h.dense _ Metric.isOpen_ball ⟨p, Metric.mem_ball_self (by positivity), hp⟩
  choose u hu using this
  refine ⟨u, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hu n).le) tendsto_one_div_add_atTop_nhds_zero_nat

end Good

theorem isOpen_lt_right (K : Set E) (a : E) : IsOpen {z | Lt K a z} :=
  isOpen_interior.preimage (by fun_prop : Continuous fun u : E ↦ u - a)

theorem isOpen_lt_left (K : Set E) (a : E) : IsOpen {z | Lt K z a} :=
  isOpen_interior.preimage (by fun_prop : Continuous fun u : E ↦ a - u)

section Two

variable {x y : E} {x' y' : F} {ω : ℕ → E} {ω' : ℕ → F}

/-- Step 2 of the proof of Theorem 1.4 (Section 4): existence of a partner with the same past. -/
theorem exists_rel (hK : IsCone K) (hK' : IsCone K') (h : Good K x y ω) (h' : Good K' x' y' ω')
    (hm : ∀ i j, Lt K (ω i) (ω j) ↔ Lt K' (ω' i) (ω' j)) {p : E} (hp : p ∈ Ivl K x y) :
    ∃ r ∈ Ivl K' x' y', Rel K K' ω ω' p r := by
  obtain ⟨u, hu⟩ := h.tendsto_seq hp
  obtain ⟨i, hi⟩ := h.past hK hp
  obtain ⟨j, hj⟩ := h.future hK hp
  have e1 := hu.eventually ((isOpen_lt_right K (ω i)).mem_nhds hi)
  have e2 := hu.eventually ((isOpen_lt_left K (ω j)).mem_nhds hj)
  have hc : IsCompact ((fun v ↦ ω' i + v) '' Body K' (ω' j - ω' i)) :=
    (hK'.body_compact _).image (by fun_prop)
  have hev : ∃ᶠ n in atTop, ω' (u n) ∈ (fun v ↦ ω' i + v) '' Body K' (ω' j - ω' i) := by
    refine Eventually.frequently ?_
    filter_upwards [e1, e2] with n h1 h2
    refine ⟨ω' (u n) - ω' i, ⟨interior_subset ((hm _ _).1 h1), ?_⟩, by simp⟩
    have := interior_subset ((hm _ _).1 h2)
    convert this using 1; abel
  obtain ⟨r, hr, s, hs, hlim⟩ := hc.tendsto_subseq' hev
  obtain ⟨v, hv, rfl⟩ := hr
  have hr1 : ω' i + v - ω' i ∈ K' := by simpa using hv.1
  have hr2 : ω' j - (ω' i + v) ∈ K' := by convert hv.2 using 1; abel
  have hrI : ω' i + v ∈ Ivl K' x' y' := by
    constructor
    · have := hK'.int_add (h'.mem i).1 hr1
      unfold Lt; convert this using 1; abel
    · have := hK'.add_int hr2 (h'.mem j).2
      unfold Lt; convert this using 1; abel
  refine ⟨_, hrI, fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩⟩
  · obtain ⟨l, h1, h2⟩ := h.mid hK (h.mem k) hp hk
    have e3 := (hu.comp hs.tendsto_atTop).eventually ((isOpen_lt_right K (ω l)).mem_nhds h2)
    have hmem : ω' i + v - ω' l ∈ K' := by
      refine hK'.closed.mem_of_tendsto (hlim.sub_const (ω' l)) ?_
      filter_upwards [e3] with n hn using interior_subset ((hm _ _).1 hn)
    have := hK'.int_add ((hm _ _).1 h1) hmem
    unfold Lt; convert this using 1; abel
  · obtain ⟨l, h1, h2⟩ := h'.mid hK' (h'.mem k) hrI hk
    have e3 := hlim.eventually ((isOpen_lt_right K' (ω' l)).mem_nhds h2)
    have hmem : p - ω l ∈ K := by
      refine hK.closed.mem_of_tendsto ((hu.comp hs.tendsto_atTop).sub_const (ω l)) ?_
      filter_upwards [e3] with n hn using interior_subset ((hm _ _).2 hn)
    have := hK.int_add ((hm _ _).2 h1) hmem
    unfold Lt; convert this using 1; abel

theorem Rel.symm {p : E} {r : F} (h : Rel K K' ω ω' p r) : Rel K' K ω' ω r p := fun k ↦ (h k).symm

theorem Rel.unique (hK' : IsCone K') (h' : Good K' x' y' ω') {p : E} {r r' : F}
    (hr : r ∈ Ivl K' x' y') (hr' : r' ∈ Ivl K' x' y') (h1 : Rel K K' ω ω' p r)
    (h2 : Rel K K' ω ω' p r') : r = r' := by
  have a := h'.sub_mem_of_past hK' hr (r' := r') fun k hk ↦ (h2 k).1 ((h1 k).2 hk)
  have b := h'.sub_mem_of_past hK' hr' (r' := r) fun k hk ↦ (h1 k).1 ((h2 k).2 hk)
  rw [← neg_sub] at b
  exact (sub_eq_zero.1 (hK'.pointed _ a b)).symm

theorem Rel.lt (hK : IsCone K) (hK' : IsCone K') (h : Good K x y ω) (h' : Good K' x' y' ω')
    (hm : ∀ i j, Lt K (ω i) (ω j) ↔ Lt K' (ω' i) (ω' j)) {p q : E} {r s : F}
    (hp : p ∈ Ivl K x y) (hq : q ∈ Ivl K x y) (hr : r ∈ Ivl K' x' y')
    (h1 : Rel K K' ω ω' p r) (h2 : Rel K K' ω ω' q s) (hpq : Lt K p q) : Lt K' r s := by
  obtain ⟨k, hk1, hk2⟩ := h.mid hK hp hq hpq
  have a := h'.sub_mem_of_past hK' hr (r' := ω' k) fun j hj ↦
    (hm _ _).1 (hK.lt_trans ((h1 j).2 hj) hk1)
  have := hK'.add_int a ((h2 k).1 hk2)
  unfold Lt; convert this using 1; abel

/-- Steps 2 and 3 of the proof of Theorem 1.4 (Section 4). -/
theorem exists_iso_of_good (hK : IsCone K) (hK' : IsCone K') (hxy : Lt K x y)
    (hxy' : Lt K' x' y') (h : Good K x y ω) (h' : Good K' x' y' ω')
    (hm : ∀ i j, Lt K (ω i) (ω j) ↔ Lt K' (ω' i) (ω' j)) :
    ∃ φ : E → F, ∃ κ : ℝ, IsIso K K' x y x' y' κ φ := by
  classical
  have hm' : ∀ i j, Lt K' (ω' i) (ω' j) ↔ Lt K (ω i) (ω j) := fun i j ↦ (hm i j).symm
  have ex : ∀ p : E, ∃ r : F, p ∈ Ivl K x y → r ∈ Ivl K' x' y' ∧ Rel K K' ω ω' p r := by
    intro p
    by_cases hp : p ∈ Ivl K x y
    · obtain ⟨r, hr, hrel⟩ := exists_rel hK hK' h h' hm hp
      exact ⟨r, fun _ ↦ ⟨hr, hrel⟩⟩
    · exact ⟨0, fun h ↦ absurd h hp⟩
  choose φ hφ using ex
  have hlt : ∀ p ∈ Ivl K x y, ∀ q ∈ Ivl K x y, Lt K p q ↔ Lt K' (φ p) (φ q) := by
    intro p hp q hq
    exact ⟨Rel.lt hK hK' h h' hm hp hq (hφ p hp).1 (hφ p hp).2 (hφ q hq).2,
      Rel.lt hK' hK h' h hm' (hφ p hp).1 (hφ q hq).1 hp (hφ p hp).2.symm (hφ q hq).2.symm⟩
  have hω : ∀ k, φ (ω k) = ω' k := fun k ↦
    Rel.unique hK' h' (hφ _ (h.mem k)).1 (h'.mem k) (hφ _ (h.mem k)).2 fun j ↦ hm j k
  have v0 : 0 < volume.real (Ivl K x y) :=
    ENNReal.toReal_pos (hK.volume_ivl_pos hxy).ne' (hK.volume_ivl_lt_top x y).ne
  have v0' : 0 < volume.real (Ivl K' x' y') :=
    ENNReal.toReal_pos (hK'.volume_ivl_pos hxy').ne' (hK'.volume_ivl_lt_top x' y').ne
  refine ⟨φ, volume.real (Ivl K' x' y') / volume.real (Ivl K x y), ⟨?_, ?_, ?_⟩, hlt, ?_⟩
  · exact fun p hp ↦ (hφ p hp).1
  · intro p hp q hq hpq
    have h1 := (hφ p hp).2
    rw [hpq] at h1
    exact Rel.unique hK h hp hq h1.symm (hφ q hq).2.symm
  · intro r hr
    obtain ⟨p, hp, hrel⟩ := exists_rel hK' hK h' h hm' hr
    exact ⟨p, hp, Rel.unique hK' h' (hφ p hp).1 hr (hφ p hp).2 hrel.symm⟩
  · intro p hp q hq hpq
    have h1 := h.freq p hp q hq hpq
    have h2 := h'.freq _ (hφ p hp).1 _ (hφ q hq).1 ((hlt p hp q hq).1 hpq)
    have h3 : freq ω' (Ivl K' (φ p) (φ q)) = freq ω (Ivl K p q) := by
      ext n
      unfold freq
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have : ω k ∈ Ivl K p q ↔ ω' k ∈ Ivl K' (φ p) (φ q) := by
        rw [← hω k]
        exact and_congr (hlt _ hp _ (h.mem k)) (hlt _ (h.mem k) _ hq)
      simp only [indicator_apply, this]
    rw [h3] at h2
    have h4 := tendsto_nhds_unique h1 h2
    rw [div_eq_div_iff v0.ne' v0'.ne'] at h4
    field_simp
    linarith

end Two
end Kaneko
