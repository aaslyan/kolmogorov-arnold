module

public import KolmogorovArnold.BaireSpace
public import KolmogorovArnold.GridCovering
public import KolmogorovArnold.Prelims

/-!
# Kahane's Open-Dense Approximation Lemma

Given `n ≥ 1` and `ℚ`-linearly independent positive weights `lam : Fin n → ℝ` summing to `1`,
we define for each `f : C(Fin n → UnitI, ℝ)` the set `goodOpenSet n lam f ⊆ PhiSpace n` of tuples
`Φ` admitting a bounded continuous outer function `g : C(ℝ, ℝ)` (`‖g‖_∞ ≤ ‖f‖ / (2n + 1)`) such that
`‖f - ∑ q, g ∘ (∑ p, lam p * Φ q ∘ proj_p)‖_∞ < (1 - 1 / (2(2n + 1))) * ‖f‖`.

We prove:
- `isOpen_goodOpenSet`: `goodOpenSet n lam f` is open in `PhiSpace n`.
- `dense_goodOpenSet`: for `f ≠ 0`, `goodOpenSet n lam f` is dense in `PhiSpace n`.
-/

@[expose] public section

namespace KolmogorovArnold

noncomputable section

/-- Contraction weight `α(n) = 1 / (2n + 1)`. -/
def kahaneAlpha (n : ℕ) : ℝ := 1 / (2 * n + 1 : ℝ)

theorem kahaneAlpha_pos (n : ℕ) : 0 < kahaneAlpha n := by
  unfold kahaneAlpha; positivity

/-- Inner linear combination `ψ_q(x) = ∑ p, lam p * Φ q (x p)`. -/
def sumPhi (n : ℕ) (lam : Fin n → ℝ) (Φ : PhiSpace n) (q : Fin (2 * n + 1))
    (x : Fin n → UnitI) : ℝ :=
  ∑ p : Fin n, lam p * (Φ q).1 (x p)

theorem sumPhi_mem_Icc (n : ℕ) {lam : Fin n → ℝ} (hlam_pos : ∀ p, 0 < lam p)
    (hlam_sum : ∑ p, lam p = 1) (Φ : PhiSpace n) (q : Fin (2 * n + 1))
    (x : Fin n → UnitI) : sumPhi n lam Φ q x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold sumPhi
  constructor
  · exact Finset.sum_nonneg fun p _ => mul_nonneg (le_of_lt (hlam_pos p)) ((Φ q).2.2 (x p)).1
  · calc ∑ p : Fin n, lam p * (Φ q).1 (x p)
        ≤ ∑ p : Fin n, lam p * 1 := Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left ((Φ q).2.2 (x p)).2 (le_of_lt (hlam_pos p))
      _ = ∑ p : Fin n, lam p := by simp
      _ = 1 := hlam_sum

@[fun_prop]
theorem continuous_sumPhi (n : ℕ) (lam : Fin n → ℝ) (Φ : PhiSpace n) (q : Fin (2 * n + 1)) :
    Continuous (sumPhi n lam Φ q) := by
  unfold sumPhi
  fun_prop

/-- The open-dense subset of `PhiSpace n` corresponding to approximating `f` within
`(1 - α(n)/2) * ‖f‖` using an outer function `g` bounded by `α(n) * ‖f‖`. -/
def goodOpenSet (n : ℕ) (lam : Fin n → ℝ) (f : C(Fin n → UnitI, ℝ)) : Set (PhiSpace n) :=
  { Φ : PhiSpace n |
    ∃ g : C(ℝ, ℝ),
      (∀ t : ℝ, |g t| ≤ kahaneAlpha n * ‖f‖) ∧
      (∀ x : Fin n → UnitI,
        |f x - ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x)| <
          (1 - kahaneAlpha n / 2) * ‖f‖) }

/-! ### Part 1: Openness of `goodOpenSet` -/

theorem isOpen_goodOpenSet (n : ℕ) {lam : Fin n → ℝ} (hlam_pos : ∀ p, 0 < lam p)
    (hlam_sum : ∑ p, lam p = 1) (f : C(Fin n → UnitI, ℝ)) :
    IsOpen (goodOpenSet n lam f) := by
  rw [Metric.isOpen_iff]
  intro Φ₀ hΦ₀
  rcases hΦ₀ with ⟨g, hg_bd, hg_err⟩
  let c : ℝ := (1 - kahaneAlpha n / 2) * ‖f‖
  let errFn : (Fin n → UnitI) → ℝ :=
    fun x => |f x - ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ₀ q x)|
  have herr_cont : Continuous errFn := by
    have hq : ∀ q : Fin (2 * n + 1), Continuous fun x => g (sumPhi n lam Φ₀ q x) :=
      fun q => g.continuous.comp (continuous_sumPhi n lam Φ₀ q)
    change Continuous fun x => |f x - ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ₀ q x)|
    fun_prop
  have hne : (Set.univ : Set (Fin n → UnitI)).Nonempty :=
    ⟨fun _ => ⟨0, by norm_num⟩, Set.mem_univ _⟩
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_univ.exists_isMaxOn hne herr_cont.continuousOn
  have hgap : 0 < c - errFn x₀ := sub_pos.mpr (hg_err x₀)
  let η : ℝ := (c - errFn x₀) / (2 * (2 * n + 1 : ℝ))
  have hη : 0 < η := by
    have : (0 : ℝ) < 2 * (2 * n + 1 : ℝ) := by positivity
    exact div_pos hgap this
  have huc : UniformContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous g.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := huc η hη
  refine ⟨δ, hδ_pos, fun Φ hΦ => ⟨g, hg_bd, fun x => ?_⟩⟩
  have hdist_lt : dist Φ Φ₀ < δ := hΦ
  have hsum_diff : ∀ q : Fin (2 * n + 1),
      |g (sumPhi n lam Φ q x) - g (sumPhi n lam Φ₀ q x)| < η := by
    intro q
    have h1 : sumPhi n lam Φ q x ∈ Set.Icc (0 : ℝ) 1 := sumPhi_mem_Icc n hlam_pos hlam_sum Φ q x
    have h2 : sumPhi n lam Φ₀ q x ∈ Set.Icc (0 : ℝ) 1 := sumPhi_mem_Icc n hlam_pos hlam_sum Φ₀ q x
    have harg : dist (sumPhi n lam Φ q x) (sumPhi n lam Φ₀ q x) < δ := by
      rw [Real.dist_eq]
      have hsub : sumPhi n lam Φ q x - sumPhi n lam Φ₀ q x =
          ∑ p : Fin n, lam p * ((Φ q).1 (x p) - (Φ₀ q).1 (x p)) := by
        unfold sumPhi
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hsub]
      have hq_dist : dist (Φ q) (Φ₀ q) < δ :=
        lt_of_le_of_lt (dist_le_pi_dist Φ Φ₀ q) hdist_lt
      calc |∑ p : Fin n, lam p * ((Φ q).1 (x p) - (Φ₀ q).1 (x p))|
          ≤ ∑ p : Fin n, |lam p * ((Φ q).1 (x p) - (Φ₀ q).1 (x p))| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ p : Fin n, lam p * dist ((Φ q).1 (x p)) ((Φ₀ q).1 (x p)) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [abs_mul, abs_of_pos (hlam_pos p), Real.dist_eq]
        _ ≤ ∑ p : Fin n, lam p * dist (Φ q) (Φ₀ q) := by
            refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (le_of_lt (hlam_pos p))
            exact ContinuousMap.dist_apply_le_dist (x p)
        _ = (∑ p : Fin n, lam p) * dist (Φ q) (Φ₀ q) := (Finset.sum_mul _ _ _).symm
        _ = dist (Φ q) (Φ₀ q) := by rw [hlam_sum, one_mul]
        _ < δ := hq_dist
    simpa [Real.dist_eq] using hδ_uc _ h1 _ h2 harg
  have htot :
      |∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ₀ q x) -
       ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x)| < (c - errFn x₀) / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ q : Fin (2 * n + 1), (g (sumPhi n lam Φ₀ q x) - g (sumPhi n lam Φ q x))|
        ≤ ∑ q : Fin (2 * n + 1), |g (sumPhi n lam Φ₀ q x) - g (sumPhi n lam Φ q x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _q : Fin (2 * n + 1), η := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ => ?_
          rw [abs_sub_comm]
          exact hsum_diff q
      _ = (2 * n + 1 : ℝ) * η := by simp
      _ = (c - errFn x₀) / 2 := by
          dsimp [η]
          have hpos : (2 * n + 1 : ℝ) ≠ 0 := by positivity
          field_simp
  have htri :
      |f x - ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x)| ≤
        errFn x + |∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ₀ q x) -
          ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x)| := by
    dsimp [errFn]
    have hsplit : f x - ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x) =
        (f x - ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ₀ q x)) +
        (∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ₀ q x) -
         ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x)) := by ring
    rw [hsplit]
    exact abs_add_le _ _
  have hxmax : errFn x ≤ errFn x₀ := hx₀_max (Set.mem_univ x)
  change |f x - ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x)| < c
  linarith

/-! ### Part 2: Smoothly Cushioned Strict Extension Helper -/

/-- Clamp a real number into `UnitI = [0, 1]`. -/
def clampUnit (t : ℝ) : UnitI :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

@[fun_prop]
theorem continuous_clampUnit : Continuous clampUnit := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem clampUnit_monotone : Monotone clampUnit := by
  intro t₁ t₂ hle
  change max 0 (min 1 t₁) ≤ max 0 (min 1 t₂)
  exact max_le_max le_rfl (min_le_min le_rfl hle)

theorem clampUnit_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (clampUnit t : ℝ) = t := by
  change max 0 (min 1 t) = t
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Cushioned strictly increasing continuous extension `ℝ → ℝ` of `φ : MonoUnit` with parameter
`ε₀ ∈ (0, 1]`:
- agrees with a cushioned perturbation of `φ` on `[0, 1]` within distance `ε₀ / 3`,
- strictly increasing on all of `ℝ`,
- maps `[-1, 3]` strictly into `(0, 1)`. -/
def cushionExt (φ : MonoUnit) (ε₀ : ℝ) (t : ℝ) : ℝ :=
  (ε₀ / 12) + (1 - ε₀ / 6) * ((1 - ε₀ / 12) * φ.1 (clampUnit t) + (ε₀ / 12) * (clampUnit t : ℝ)) +
    (ε₀ / 72) * min 0 t + (ε₀ / 72) * max 0 (t - 1)

theorem cushionExt_continuous (φ : MonoUnit) (ε₀ : ℝ) : Continuous (cushionExt φ ε₀) := by
  unfold cushionExt
  fun_prop

theorem cushionExt_strictMono (φ : MonoUnit) {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1) :
    StrictMono (cushionExt φ ε₀) := by
  intro t₁ t₂ hlt
  unfold cushionExt
  have hu_le : clampUnit t₁ ≤ clampUnit t₂ := clampUnit_monotone (le_of_lt hlt)
  have hu_val : (clampUnit t₁ : ℝ) ≤ (clampUnit t₂ : ℝ) := hu_le
  have hφ_le : φ.1 (clampUnit t₁) ≤ φ.1 (clampUnit t₂) := φ.2.1 hu_le
  have hmin_le : min 0 t₁ ≤ min 0 t₂ := min_le_min le_rfl (le_of_lt hlt)
  have hmax_le : max 0 (t₁ - 1) ≤ max 0 (t₂ - 1) := max_le_max le_rfl (by linarith)
  have hc1 : 0 < 1 - ε₀ / 6 := by linarith
  have hc2 : 0 ≤ 1 - ε₀ / 12 := by linarith
  have hbase_le : (1 - ε₀ / 12) * φ.1 (clampUnit t₁) ≤ (1 - ε₀ / 12) * φ.1 (clampUnit t₂) :=
    mul_le_mul_of_nonneg_left hφ_le hc2
  have hinner_le :
      (1 - ε₀ / 12) * φ.1 (clampUnit t₁) + (ε₀ / 12) * (clampUnit t₁ : ℝ) ≤
      (1 - ε₀ / 12) * φ.1 (clampUnit t₂) + (ε₀ / 12) * (clampUnit t₂ : ℝ) := by
    nlinarith
  have hscaled_le :
      (1 - ε₀ / 6) * ((1 - ε₀ / 12) * φ.1 (clampUnit t₁) + (ε₀ / 12) * (clampUnit t₁ : ℝ)) ≤
      (1 - ε₀ / 6) * ((1 - ε₀ / 12) * φ.1 (clampUnit t₂) + (ε₀ / 12) * (clampUnit t₂ : ℝ)) :=
    mul_le_mul_of_nonneg_left hinner_le (le_of_lt hc1)
  by_cases ht1 : t₁ < 0
  · have hmin_lt : min 0 t₁ < min 0 t₂ := by
      rw [min_eq_right (le_of_lt ht1)]
      exact lt_min ht1 hlt
    nlinarith
  · push Not at ht1
    by_cases ht2 : t₂ ≤ 1
    · have hu1 : (clampUnit t₁ : ℝ) = t₁ := clampUnit_of_mem ⟨ht1, le_trans (le_of_lt hlt) ht2⟩
      have hu2 : (clampUnit t₂ : ℝ) = t₂ := clampUnit_of_mem ⟨le_trans ht1 (le_of_lt hlt), ht2⟩
      have hu_lt : (clampUnit t₁ : ℝ) < (clampUnit t₂ : ℝ) := by rw [hu1, hu2]; exact hlt
      have hinner_lt :
          (1 - ε₀ / 12) * φ.1 (clampUnit t₁) + (ε₀ / 12) * (clampUnit t₁ : ℝ) <
          (1 - ε₀ / 12) * φ.1 (clampUnit t₂) + (ε₀ / 12) * (clampUnit t₂ : ℝ) := by
        nlinarith
      have hscaled_lt :
          (1 - ε₀ / 6) * ((1 - ε₀ / 12) * φ.1 (clampUnit t₁) + (ε₀ / 12) * (clampUnit t₁ : ℝ)) <
          (1 - ε₀ / 6) * ((1 - ε₀ / 12) * φ.1 (clampUnit t₂) + (ε₀ / 12) * (clampUnit t₂ : ℝ)) :=
        mul_lt_mul_of_pos_left hinner_lt hc1
      nlinarith
    · push Not at ht2
      have hmax_lt : max 0 (t₁ - 1) < max 0 (t₂ - 1) := by
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ t₂ - 1)]
        exact max_lt (by linarith) (by linarith)
      nlinarith

theorem cushionExt_mem_Ioo (φ : MonoUnit) {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 3) :
    0 < cushionExt φ ε₀ t ∧ cushionExt φ ε₀ t < 1 := by
  unfold cushionExt
  have hφ := φ.2.2 (clampUnit t)
  have hu := (clampUnit t).2
  have hmin_ge : -1 ≤ min 0 t := le_min (by norm_num) ht.1
  have hmin_le : min 0 t ≤ 0 := min_le_left _ _
  have hmax_ge : 0 ≤ max 0 (t - 1) := le_max_left _ _
  have hmax_le : max 0 (t - 1) ≤ 2 := max_le (by norm_num) (by linarith [ht.2])
  have hconv_ge : 0 ≤ (1 - ε₀ / 12) * φ.1 (clampUnit t) + (ε₀ / 12) * (clampUnit t : ℝ) := by
    nlinarith [hφ.1, hu.1]
  have hconv_le : (1 - ε₀ / 12) * φ.1 (clampUnit t) + (ε₀ / 12) * (clampUnit t : ℝ) ≤ 1 := by
    nlinarith [hφ.2, hu.2]
  constructor <;> nlinarith

theorem cushionExt_dist_on_unit (φ : MonoUnit) {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1)
    (x : UnitI) : |cushionExt φ ε₀ (x : ℝ) - φ.1 x| ≤ ε₀ / 3 := by
  unfold cushionExt
  have hu : clampUnit (x : ℝ) = x := Subtype.ext (clampUnit_of_mem x.2)
  rw [hu, min_eq_left x.2.1, max_eq_left (by linarith [x.2.2] : (x : ℝ) - 1 ≤ 0)]
  have hφ := φ.2.2 x
  have hx := x.2
  set w : ℝ := (1 - ε₀ / 12) * φ.1 x + (ε₀ / 12) * (x : ℝ) with hw
  have hw0 : 0 ≤ w := by nlinarith [hw, hφ.1, hx.1]
  have hw1 : w ≤ 1 := by nlinarith [hw, hφ.2, hx.2]
  have hw_lo : -(ε₀ / 12) ≤ w - φ.1 x := by nlinarith [hw, hφ.1, hφ.2, hx.1, hx.2]
  have hw_hi : w - φ.1 x ≤ ε₀ / 12 := by nlinarith [hw, hφ.1, hφ.2, hx.1, hx.2]
  rw [abs_le]
  constructor <;> nlinarith [hw0, hw1, hw_lo, hw_hi]

/-! ### Part 3: Density of `goodOpenSet` -/

theorem dense_goodOpenSet {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ}
    (hlam_li : LinearIndependent ℚ lam)
    {f : C(Fin n → UnitI, ℝ)} (hf : f ≠ 0) :
    Dense (goodOpenSet n lam f) := by
  classical
  rw [Metric.dense_iff]
  intro Φ₀ ε hε
  let M : ℝ := ‖f‖
  have hM_pos : 0 < M := norm_pos_iff.mpr hf
  let α : ℝ := kahaneAlpha n
  have hα_pos : 0 < α := kahaneAlpha_pos n
  let ε₀ : ℝ := min ε 1
  have hε0_pos : 0 < ε₀ := lt_min hε one_pos
  have hε0_le_one : ε₀ ≤ 1 := min_le_right _ _
  have hε0_le_ε : ε₀ ≤ ε := min_le_left _ _
  -- Step 1: Cushioned strictly increasing extensions φ1 q on ℝ.
  let φ1 : Fin (2 * n + 1) → ℝ → ℝ := fun q => cushionExt (Φ₀ q) ε₀
  -- Step 2: Uniform continuity mesh δ for f and all φ1 q on [-1, 3].
  have hf_uc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  rw [Metric.uniformContinuous_iff] at hf_uc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hf_uc (α * M / 4) (by positivity)
  have hφ1_uc : ∀ q : Fin (2 * n + 1), ∃ δq > 0,
      ∀ t ∈ Set.Icc (-1 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 3,
        |t - s| < δq → |φ1 q t - φ1 q s| < ε₀ / 6 := by
    intro q
    have huc : UniformContinuousOn (cushionExt (Φ₀ q) ε₀) (Set.Icc (-1 : ℝ) 3) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (cushionExt_continuous (Φ₀ q) ε₀).continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δq, hδq, h⟩ := huc (ε₀ / 6) (by positivity)
    exact ⟨δq, hδq, fun t ht s hs hts => by simpa [Real.dist_eq] using h t ht s hs hts⟩
  choose δq hδq_pos hδq_spec using hφ1_uc
  let δ₂ : ℝ := Finset.univ.inf' Finset.univ_nonempty δq
  have hδ₂_pos : 0 < δ₂ := by
    rw [Finset.lt_inf'_iff]
    intro q _; exact hδq_pos q
  have hδ₂_spec : ∀ q : Fin (2 * n + 1), ∀ t ∈ Set.Icc (-1 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 3,
      |t - s| < δ₂ → |φ1 q t - φ1 q s| < ε₀ / 6 := by
    intro q t ht s hs hts
    exact hδq_spec q t ht s hs (lt_of_lt_of_le hts (Finset.inf'_le δq (Finset.mem_univ q)))
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  -- Choose K ≥ 1 such that 2 / K < δ (so (4n + 1) * γ < 2 / K < δ).
  obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (half_pos hδ_pos)
  let K : ℕ := K₀ + 1
  have hK1 : 1 ≤ K := by omega
  let γ : ℝ := 1 / ((2 * n + 1 : ℝ) * (K : ℝ))
  have hγ_pos : 0 < γ := by positivity
  have h2K_lt : 2 / (K : ℝ) < δ := by
    have h1 : 1 / (K : ℝ) < δ / 2 := by simpa [K] using hK₀
    have h2 : 2 / (K : ℝ) = 2 * (1 / (K : ℝ)) := by ring
    linarith
  have h4nγ_lt : (4 * n + 1 : ℝ) * γ < δ := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have h2n_pos : (0 : ℝ) < (2 * n + 1 : ℝ) := by positivity
    have hle : (4 * n + 1 : ℝ) * γ ≤ 2 / (K : ℝ) := by
      dsimp [γ]
      have hnum : (4 * n + 1 : ℝ) ≤ 2 * (2 * n + 1 : ℝ) := by linarith
      calc (4 * n + 1 : ℝ) * (1 / ((2 * n + 1 : ℝ) * (K : ℝ)))
          = (4 * n + 1 : ℝ) / ((2 * n + 1 : ℝ) * (K : ℝ)) := by ring
        _ ≤ (2 * (2 * n + 1 : ℝ)) / ((2 * n + 1 : ℝ) * (K : ℝ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = 2 / (K : ℝ) := by field_simp
    exact lt_of_le_of_lt hle h2K_lt
  have h2nγ_lt : (2 * n : ℝ) * γ < δ := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have : (2 * n : ℝ) * γ ≤ (4 * n + 1 : ℝ) * γ := by nlinarith
    exact lt_of_le_of_lt this h4nγ_lt
  -- Step 3: Indexed grid endpoints a q j, b q j for j : Fin (K + 2).
  let a : Fin (2 * n + 1) → Fin (K + 2) → ℝ := fun q j => gridA n γ q ((j.val : ℤ) - 1)
  let b : Fin (2 * n + 1) → Fin (K + 2) → ℝ := fun q j => gridB n γ q ((j.val : ℤ) - 1)
  have hab_lt : ∀ q j, a q j < b q j := by
    intro q j
    have hsub := gridB_sub_gridA n γ q ((j.val : ℤ) - 1)
    have hn_pos : (0 : ℝ) < (2 * n : ℝ) * γ := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    linarith
  have hgap : ∀ q (j : Fin (K + 1)), b q j.castSucc < a q j.succ := by
    intro q j
    dsimp [a, b]
    have hcast : ((j.val : ℤ) + 1 - 1) = ((j.val : ℤ) - 1) + 1 := by ring
    rw [hcast]
    exact gridB_lt_gridA_succ n hγ_pos q _
  have hab_in_box : ∀ q j, a q j ∈ Set.Icc (-1 : ℝ) 3 ∧ b q j ∈ Set.Icc (-1 : ℝ) 3 := by
    intro q j
    have hcov := grid_endpoints_cover_unit n hK1 q
    dsimp only at hcov
    have ha_ge : gridA n γ q (-1) ≤ a q j := by
      dsimp [a, gridA]
      have hj0 : (0 : ℤ) ≤ (j.val : ℤ) := Int.natCast_nonneg j.val
      have h1 : (-1 : ℤ) * (2 * n + 1 : ℤ) + (q.val : ℤ) ≤
          ((j.val : ℤ) - 1) * (2 * n + 1 : ℤ) + (q.val : ℤ) := by nlinarith
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (le_of_lt hγ_pos)
    have hb_le : b q j ≤ gridB n γ q (K : ℤ) := by
      dsimp [b, gridB]
      have hjK : (j.val : ℤ) - 1 ≤ (K : ℤ) := by omega
      have hM : (0 : ℤ) < 2 * (n : ℤ) + 1 := by omega
      have h1 : ((j.val : ℤ) - 1) * (2 * n + 1 : ℤ) + (q.val : ℤ) + (2 * n : ℤ) ≤
          (K : ℤ) * (2 * n + 1 : ℤ) + (q.val : ℤ) + (2 * n : ℤ) := by nlinarith
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (le_of_lt hγ_pos)
    have hlt := hab_lt q j
    exact ⟨⟨by linarith [hcov.1], by linarith [hcov.2.2.2]⟩,
           ⟨by linarith [hcov.1], by linarith [hcov.2.2.2]⟩⟩
  -- Step 4: Choose pairwise distinct rationals r (q, j) ∈ (φ1 q (a q j), φ1 q (b q j)).
  obtain ⟨r, hr_inj, hr_btwn⟩ := exists_distinct_rationals_in_intervals
    (fun p : Fin (2 * n + 1) × Fin (K + 2) => φ1 p.1 (a p.1 p.2))
    (fun p : Fin (2 * n + 1) × Fin (K + 2) => φ1 p.1 (b p.1 p.2))
    (fun p => cushionExt_strictMono (Φ₀ p.1) hε0_pos hε0_le_one (hab_lt p.1 p.2))
  have hr_mono : ∀ q, Monotone fun j => (r (q, j) : ℝ) := by
    intro q j₁ j₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hb_lt_a : b q j₁ < a q j₂ := by
        dsimp [a, b, gridA, gridB]
        have h1 : ((j₁.val : ℤ) - 1) * (2 * n + 1 : ℤ) + (q.val : ℤ) + (2 * n : ℤ) <
            ((j₂.val : ℤ) - 1) * (2 * n + 1 : ℤ) + (q.val : ℤ) := by
          have : (j₁.val : ℤ) + 1 ≤ (j₂.val : ℤ) := by exact_mod_cast hlt
          nlinarith
        exact mul_lt_mul_of_pos_right (by exact_mod_cast h1) hγ_pos
      have h1 := (hr_btwn (q, j₁)).2
      have h2 := cushionExt_strictMono (Φ₀ q) hε0_pos hε0_le_one hb_lt_a
      have h3 := (hr_btwn (q, j₂)).1
      linarith
  have hr_range : ∀ q j, (r (q, j) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro q j
    have ha_box := (hab_in_box q j).1
    have hb_box := (hab_in_box q j).2
    have h0 := (cushionExt_mem_Ioo (Φ₀ q) hε0_pos hε0_le_one ha_box).1
    have h1 := (cushionExt_mem_Ioo (Φ₀ q) hε0_pos hε0_le_one hb_box).2
    exact ⟨le_of_lt (lt_trans h0 (hr_btwn (q, j)).1), le_of_lt (lt_trans (hr_btwn (q, j)).2 h1)⟩
  -- Step 5: Construct Φ : PhiSpace n via monotoneRampFun.
  let ramp : Fin (2 * n + 1) → C(ℝ, ℝ) :=
    fun q => monotoneRampFun (K + 1) (a q) (b q) (fun j => (r (q, j) : ℝ))
  let Φ : PhiSpace n := fun q =>
    ⟨⟨fun x : UnitI => ramp q (x : ℝ), (ramp q).continuous.comp continuous_subtype_val⟩,
     ⟨fun x y hxy => monotoneRampFun_monotone (hgap q) (hr_mono q) hxy,
      fun x => monotoneRampFun_mem_Icc (hr_mono q) (hr_range q) (x : ℝ)⟩⟩
  have hΦ_eq_on_grid : ∀ q j (x : UnitI), (x : ℝ) ∈ Set.Icc (a q j) (b q j) →
      (Φ q).1 x = (r (q, j) : ℝ) := by
    intro q j x hx
    dsimp [Φ, ramp]
    exact monotoneRampFun_eq_on_Icc (fun i => le_of_lt (hab_lt q i)) (hgap q) j hx
  -- Check dist Φ Φ₀ < ε.
  have hΦ_dist : dist Φ Φ₀ < ε := by
    rw [dist_pi_lt_iff hε]
    intro q
    change dist (Φ q).1 (Φ₀ q).1 < ε
    rw [ContinuousMap.dist_lt_iff hε]
    intro x
    rw [Real.dist_eq]
    have hclose1 : |(Φ q).1 x - φ1 q (x : ℝ)| < ε₀ / 6 := by
      -- Since a q 0 ≤ 0 ≤ x ≤ 1 ≤ b q (Fin.last (K + 1)), x lies in either some [a q j, b q j]
      -- or some gap [b q j.castSucc, a q j.succ].
      have hcov := grid_endpoints_cover_unit n hK1 q
      dsimp only at hcov
      have ha0 : a q 0 ≤ (x : ℝ) := by
        dsimp [a]; exact le_trans hcov.2.1 x.2.1
      have hbL : (x : ℝ) ≤ b q (Fin.last (K + 1)) := by
        dsimp [b]
        rw [show (K : ℤ) + 1 - 1 = (K : ℤ) by ring]
        exact le_trans x.2.2 hcov.2.2.1
      by_cases hex : ∃ j : Fin (K + 2), (x : ℝ) ∈ Set.Icc (a q j) (b q j)
      · rcases hex with ⟨j, hj⟩
        rw [hΦ_eq_on_grid q j x hj]
        have hφ_lo : φ1 q (a q j) ≤ φ1 q (x : ℝ) :=
          (cushionExt_strictMono (Φ₀ q) hε0_pos hε0_le_one).monotone hj.1
        have hφ_hi : φ1 q (x : ℝ) ≤ φ1 q (b q j) :=
          (cushionExt_strictMono (Φ₀ q) hε0_pos hε0_le_one).monotone hj.2
        have hosc : φ1 q (b q j) - φ1 q (a q j) < ε₀ / 6 := by
          have habs := hδ₂_spec q (b q j) (hab_in_box q j).2 (a q j) (hab_in_box q j).1 (by
            rw [abs_of_pos (sub_pos.mpr (hab_lt q j))]
            have hsub := gridB_sub_gridA n γ q ((j.val : ℤ) - 1)
            change gridB n γ q _ - gridA n γ q _ < δ₂
            rw [hsub]
            exact lt_of_lt_of_le h2nγ_lt (min_le_right _ _))
          rwa [abs_of_pos (sub_pos.mpr (cushionExt_strictMono (Φ₀ q) hε0_pos hε0_le_one (hab_lt q j)))] at habs
        rw [abs_lt]
        constructor <;> linarith [(hr_btwn (q, j)).1, (hr_btwn (q, j)).2]
      · -- x is in a gap: pick largest j with b q j < x.
        push Not at hex
        let S : Finset (Fin (K + 2)) := Finset.univ.filter fun j => b q j < (x : ℝ)
        have h0_mem : (0 : Fin (K + 2)) ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hle; push Not at hle
          exact hex 0 ⟨ha0, hle⟩
        let j₀ : Fin (K + 2) := S.max' ⟨0, h0_mem⟩
        have hj₀_mem : j₀ ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
        have hbj₀ : b q j₀ < (x : ℝ) := (Finset.mem_filter.mp hj₀_mem).2
        have hj₀_lt : j₀.val < K + 1 := by
          by_contra hge
          have heq : j₀ = Fin.last (K + 1) := Fin.ext (by simp [Fin.last]; omega)
          rw [heq] at hbj₀
          linarith
        let j : Fin (K + 1) := ⟨j₀.val, hj₀_lt⟩
        have hj_cast : j.castSucc = j₀ := Fin.ext rfl
        have hxa : (x : ℝ) < a q j.succ := by
          by_contra hge; push Not at hge
          have hxb : b q j.succ < (x : ℝ) := by
            by_contra hle; push Not at hle
            exact hex j.succ ⟨hge, hle⟩
          have hmem_succ : j.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩
          have hle_max : j.succ ≤ j₀ := Finset.le_max' S j.succ hmem_succ
          have hj_lt : j.val + 1 ≤ j₀.val := hle_max
          have hj_eq : j.val = j₀.val := rfl
          omega
        have hΦ_lo : (r (q, j.castSucc) : ℝ) ≤ (Φ q).1 x := by
          have hb_eq : ramp q (b q j.castSucc) = (r (q, j.castSucc) : ℝ) :=
            monotoneRampFun_eq_on_Icc (fun i => le_of_lt (hab_lt q i)) (hgap q) j.castSucc
              ⟨le_of_lt (hab_lt q j.castSucc), le_rfl⟩
          rw [← hb_eq]
          exact monotoneRampFun_monotone (hgap q) (hr_mono q) (le_of_lt (hj_cast.symm ▸ hbj₀))
        have hΦ_hi : (Φ q).1 x ≤ (r (q, j.succ) : ℝ) := by
          have ha_eq : ramp q (a q j.succ) = (r (q, j.succ) : ℝ) :=
            monotoneRampFun_eq_on_Icc (fun i => le_of_lt (hab_lt q i)) (hgap q) j.succ
              ⟨le_rfl, le_of_lt (hab_lt q j.succ)⟩
          rw [← ha_eq]
          exact monotoneRampFun_monotone (hgap q) (hr_mono q) (le_of_lt hxa)
        have hφ_lo : φ1 q (a q j.castSucc) ≤ φ1 q (x : ℝ) :=
          (cushionExt_strictMono (Φ₀ q) hε0_pos hε0_le_one).monotone
            (le_trans (le_of_lt (hab_lt q j.castSucc)) (le_of_lt (hj_cast.symm ▸ hbj₀)))
        have hφ_hi : φ1 q (x : ℝ) ≤ φ1 q (b q j.succ) :=
          (cushionExt_strictMono (Φ₀ q) hε0_pos hε0_le_one).monotone
            (le_trans (le_of_lt hxa) (le_of_lt (hab_lt q j.succ)))
        have hlt_span : a q j.castSucc < b q j.succ :=
          lt_trans (lt_trans (hab_lt q j.castSucc) (hgap q j)) (hab_lt q j.succ)
        have hspan : b q j.succ - a q j.castSucc = (4 * n + 1 : ℝ) * γ := by
          dsimp [a, b]
          have h1 := gridB_sub_gridA n γ q ((j.val : ℤ) + 1 - 1)
          have h2 := gridA_succ_sub_gridA n γ q ((j.val : ℤ) - 1)
          rw [show (j.val : ℤ) - 1 + 1 = (j.val : ℤ) + 1 - 1 by ring] at h2
          linarith [h1, h2]
        have hosc : φ1 q (b q j.succ) - φ1 q (a q j.castSucc) < ε₀ / 6 := by
          have habs := hδ₂_spec q (b q j.succ) (hab_in_box q j.succ).2
            (a q j.castSucc) (hab_in_box q j.castSucc).1 (by
              rw [abs_of_pos (sub_pos.mpr hlt_span), hspan]
              exact lt_of_lt_of_le h4nγ_lt (min_le_right _ _))
          rwa [abs_of_pos (sub_pos.mpr (cushionExt_strictMono (Φ₀ q) hε0_pos hε0_le_one hlt_span))] at habs
        rw [abs_lt]
        constructor <;> linarith [(hr_btwn (q, j.castSucc)).1, (hr_btwn (q, j.succ)).2]
    have hclose2 : |φ1 q (x : ℝ) - (Φ₀ q).1 x| ≤ ε₀ / 3 :=
      cushionExt_dist_on_unit (Φ₀ q) hε0_pos hε0_le_one x
    have htri : |(Φ q).1 x - (Φ₀ q).1 x| ≤ |(Φ q).1 x - φ1 q (x : ℝ)| + |φ1 q (x : ℝ) - (Φ₀ q).1 x| := by
      have : (Φ q).1 x - (Φ₀ q).1 x = ((Φ q).1 x - φ1 q (x : ℝ)) + (φ1 q (x : ℝ) - (Φ₀ q).1 x) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith
  -- Step 6: Distinctness of y (q, kv) = ∑ p, lam p * r (q, kv p) and tent interpolation g.
  let Idx := Fin (2 * n + 1) × (Fin n → Fin (K + 2))
  let y : Idx → ℝ := fun idx => ∑ p : Fin n, lam p * (r (idx.1, idx.2 p) : ℝ)
  have hy_inj : Function.Injective y := by
    intro ⟨q₁, kv₁⟩ ⟨q₂, kv₂⟩ heq
    have hzero : ∑ p : Fin n, (r (q₁, kv₁ p) - r (q₂, kv₂ p)) • lam p = 0 := by
      have h1 : ∑ p : Fin n, lam p * (r (q₁, kv₁ p) : ℝ) =
          ∑ p : Fin n, lam p * (r (q₂, kv₂ p) : ℝ) := heq
      have h2 : ∑ p : Fin n, ((r (q₁, kv₁ p) : ℝ) - (r (q₂, kv₂ p) : ℝ)) * lam p = 0 := by
        have hsub : ∑ p : Fin n, (lam p * (r (q₁, kv₁ p) : ℝ) - lam p * (r (q₂, kv₂ p) : ℝ)) = 0 := by
          rw [Finset.sum_sub_distrib, sub_eq_zero]
          exact h1
        rw [← hsub]
        refine Finset.sum_congr rfl fun p _ => by ring
      simpa [Rat.smul_def, Rat.cast_sub] using h2
    have hcoeff := (Fintype.linearIndependent_iff.1 hlam_li)
      (fun p => r (q₁, kv₁ p) - r (q₂, kv₂ p)) hzero
    have hr_eq : ∀ p : Fin n, (q₁, kv₁ p) = (q₂, kv₂ p) := fun p =>
      hr_inj (sub_eq_zero.mp (hcoeff p))
    have hq_eq : q₁ = q₂ := congrArg Prod.fst (hr_eq ⟨0, by omega⟩)
    have hkv_eq : kv₁ = kv₂ := funext fun p => congrArg Prod.snd (hr_eq p)
    exact Prod.ext hq_eq hkv_eq
  let inCube (idx : Idx) (x : Fin n → UnitI) : Prop :=
    ∀ p : Fin n, (x p : ℝ) ∈ Set.Icc (a idx.1 (idx.2 p)) (b idx.1 (idx.2 p))
  let rep (idx : Idx) : Fin n → UnitI :=
    if h : ∃ x : Fin n → UnitI, inCube idx x then Classical.choose h else fun _ => ⟨0, by norm_num⟩
  have hrep_inCube : ∀ idx (x : Fin n → UnitI), inCube idx x → inCube idx (rep idx) := by
    intro idx x hx
    have hex : ∃ x, inCube idx x := ⟨x, hx⟩
    dsimp [rep]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  let s : Finset ℝ := Finset.univ.image y
  let val : ℝ → ℝ := fun t =>
    if h : ∃ idx : Idx, y idx = t then α * f (rep (Classical.choose h)) else 0
  have hval_at : ∀ idx : Idx, val (y idx) = α * f (rep idx) := by
    intro idx
    have hex : ∃ i : Idx, y i = y idx := ⟨idx, rfl⟩
    dsimp [val]
    simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex = idx := hy_inj (Classical.choose_spec hex)
    rw [hch]
  have hval_bd : ∀ t ∈ s, |val t| ≤ α * M := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨idx, _, rfl⟩
    rw [hval_at idx, abs_mul, abs_of_pos hα_pos]
    have hfx : |f (rep idx)| ≤ M := ContinuousMap.norm_coe_le_norm f (rep idx)
    exact mul_le_mul_of_nonneg_left hfx (le_of_lt hα_pos)
  obtain ⟨g, hg_interp, hg_bd⟩ := exists_continuous_interp s val (by positivity) hval_bd
  -- Step 7: Verify Φ ∈ Metric.ball Φ₀ ε ∩ goodOpenSet n lam f.
  refine ⟨Φ, hΦ_dist, g, hg_bd, fun x => ?_⟩
  let goodQ : Finset (Fin (2 * n + 1)) :=
    Finset.univ.filter fun q =>
      ∀ p : Fin n, ∃ j : Fin (K + 2), (x p : ℝ) ∈ gridInterval n γ q ((j.val : ℤ) - 1)
  have hcard_ge : n + 1 ≤ goodQ.card := card_good_grids_ge n hK1 x
  have hcard_le : goodQ.card ≤ 2 * n + 1 := by
    calc goodQ.card ≤ Fintype.card (Fin (2 * n + 1)) := Finset.card_le_univ _
      _ = 2 * n + 1 := by simp
  have hgood_err : ∀ q ∈ goodQ, |α * f x - g (sumPhi n lam Φ q x)| < α * (α * M / 4) := by
    intro q hq
    have hmem := (Finset.mem_filter.mp hq).2
    choose kv hkv using hmem
    have hcube : inCube (q, kv) x := hkv
    have hsum_eq : sumPhi n lam Φ q x = y (q, kv) := by
      unfold sumPhi y
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hΦ_eq_on_grid q (kv p) (x p) (hkv p)]
    rw [hsum_eq, hg_interp (y (q, kv)) (Finset.mem_image_of_mem y (Finset.mem_univ _)),
      hval_at (q, kv), ← mul_sub, abs_mul, abs_of_pos hα_pos]
    have hdist_rep : dist x (rep (q, kv)) < δ₁ := by
      rw [dist_pi_lt_iff hδ₁_pos]
      intro p
      change |(x p : ℝ) - (rep (q, kv) p : ℝ)| < δ₁
      have h1 := hkv p
      have h2 := hrep_inCube (q, kv) x hcube p
      have hsub := gridB_sub_gridA n γ q (((kv p).val : ℤ) - 1)
      have habs : |(x p : ℝ) - (rep (q, kv) p : ℝ)| ≤ b q (kv p) - a q (kv p) := by
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have hwid : b q (kv p) - a q (kv p) = (2 * n : ℝ) * γ := hsub
      exact lt_of_le_of_lt (hwid ▸ habs) (lt_of_lt_of_le h2nγ_lt (min_le_left _ _))
    have hf_close : |f x - f (rep (q, kv))| < α * M / 4 := by
      simpa [Real.dist_eq] using hδ₁ hdist_rep
    exact mul_lt_mul_of_pos_left hf_close hα_pos
  -- Algebraic decomposition of f x - ∑ q, g (sumPhi n lam Φ q x).
  let m : ℕ := goodQ.card
  have hsplit :
      f x - ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x) =
      (1 - (m : ℝ) * α) * f x +
      (∑ q ∈ goodQ, (α * f x - g (sumPhi n lam Φ q x))) -
      (∑ q ∈ goodQᶜ, g (sumPhi n lam Φ q x)) := by
    have hsum_split : ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x) =
        (∑ q ∈ goodQ, g (sumPhi n lam Φ q x)) + (∑ q ∈ goodQᶜ, g (sumPhi n lam Φ q x)) :=
      (Finset.sum_add_sum_compl goodQ _).symm
    rw [hsum_split, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsplit]
  have hm_nonneg : 0 ≤ 1 - (m : ℝ) * α := by
    have hm_leR : (m : ℝ) ≤ (2 * n + 1 : ℝ) := by exact_mod_cast hcard_le
    have : (m : ℝ) * α ≤ 1 := by
      dsimp [α, kahaneAlpha]
      have hpos : (0 : ℝ) < (2 * n + 1 : ℝ) := by positivity
      calc (m : ℝ) * (1 / (2 * n + 1 : ℝ)) = (m : ℝ) / (2 * n + 1 : ℝ) := by ring
        _ ≤ (2 * n + 1 : ℝ) / (2 * n + 1 : ℝ) := div_le_div_of_nonneg_right hm_leR (le_of_lt hpos)
        _ = 1 := div_self (ne_of_gt hpos)
    linarith
  have hterm1 : |(1 - (m : ℝ) * α) * f x| ≤ (1 - (m : ℝ) * α) * M := by
    rw [abs_mul, abs_of_nonneg hm_nonneg]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f x) hm_nonneg
  have hgood_ne : goodQ.Nonempty := Finset.card_pos.mp (by omega)
  have hterm2 : |∑ q ∈ goodQ, (α * f x - g (sumPhi n lam Φ q x))| < (m : ℝ) * (α * (α * M / 4)) := by
    calc |∑ q ∈ goodQ, (α * f x - g (sumPhi n lam Φ q x))|
        ≤ ∑ q ∈ goodQ, |α * f x - g (sumPhi n lam Φ q x)| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _q ∈ goodQ, (α * (α * M / 4)) := Finset.sum_lt_sum_of_nonempty hgood_ne hgood_err
      _ = (m : ℝ) * (α * (α * M / 4)) := by simp [m]
  have hcompl_card : (goodQᶜ.card : ℝ) = (2 * n + 1 : ℝ) - (m : ℝ) := by
    have hc : goodQᶜ.card = (2 * n + 1) - m := by
      rw [Finset.card_compl]; simp [m]
    rw [hc, Nat.cast_sub hcard_le]
    push_cast; ring
  have hterm3 : |∑ q ∈ goodQᶜ, g (sumPhi n lam Φ q x)| ≤ ((2 * n + 1 : ℝ) - (m : ℝ)) * (α * M) := by
    calc |∑ q ∈ goodQᶜ, g (sumPhi n lam Φ q x)|
        ≤ ∑ q ∈ goodQᶜ, |g (sumPhi n lam Φ q x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ goodQᶜ, (α * M) := Finset.sum_le_sum fun q _ => hg_bd _
      _ = (goodQᶜ.card : ℝ) * (α * M) := by simp
      _ = ((2 * n + 1 : ℝ) - (m : ℝ)) * (α * M) := by rw [hcompl_card]
  have htri :
      |(1 - (m : ℝ) * α) * f x + (∑ q ∈ goodQ, (α * f x - g (sumPhi n lam Φ q x))) -
        (∑ q ∈ goodQᶜ, g (sumPhi n lam Φ q x))| ≤
      |(1 - (m : ℝ) * α) * f x| + |∑ q ∈ goodQ, (α * f x - g (sumPhi n lam Φ q x))| +
        |∑ q ∈ goodQᶜ, g (sumPhi n lam Φ q x)| := by
    have h1 := abs_sub
      ((1 - (m : ℝ) * α) * f x + ∑ q ∈ goodQ, (α * f x - g (sumPhi n lam Φ q x)))
      (∑ q ∈ goodQᶜ, g (sumPhi n lam Φ q x))
    have h2 := abs_add_le
      ((1 - (m : ℝ) * α) * f x)
      (∑ q ∈ goodQ, (α * f x - g (sumPhi n lam Φ q x)))
    linarith only [h1, h2]
  have hm_geR : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hcard_ge
  have hm_leR : (m : ℝ) ≤ (2 * n + 1 : ℝ) := by exact_mod_cast hcard_le
  have hα_mul : (2 * n + 1 : ℝ) * α = 1 := by
    dsimp [α, kahaneAlpha]; field_simp
  have hmα_le : (m : ℝ) * α ≤ 1 := by
    calc (m : ℝ) * α ≤ (2 * n + 1 : ℝ) * α := mul_le_mul_of_nonneg_right hm_leR (le_of_lt hα_pos)
      _ = 1 := hα_mul
  have hpart2 : (m : ℝ) * (α * (α * M / 4)) ≤ (α / 4) * M := by
    calc (m : ℝ) * (α * (α * M / 4)) = ((m : ℝ) * α) * ((α / 4) * M) := by ring
      _ ≤ 1 * ((α / 4) * M) := mul_le_mul_of_nonneg_right hmα_le (by positivity)
      _ = (α / 4) * M := one_mul _
  have hpart13 : (1 - (m : ℝ) * α) * M + ((2 * n + 1 : ℝ) - (m : ℝ)) * (α * M) ≤ (1 - α) * M := by
    have hcoeff_inner : (2 * n + 1 : ℝ) - 2 * (m : ℝ) ≤ -1 := by linarith only [hm_geR]
    have hcoeff_mul : ((2 * n + 1 : ℝ) - 2 * (m : ℝ)) * α ≤ (-1) * α :=
      mul_le_mul_of_nonneg_right hcoeff_inner (le_of_lt hα_pos)
    have hcoeff : 1 + ((2 * n + 1 : ℝ) - 2 * (m : ℝ)) * α ≤ 1 - α := by linarith only [hcoeff_mul]
    calc (1 - (m : ℝ) * α) * M + ((2 * n + 1 : ℝ) - (m : ℝ)) * (α * M)
        = (1 + ((2 * n + 1 : ℝ) - 2 * (m : ℝ)) * α) * M := by ring
      _ ≤ (1 - α) * M := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hM_pos)
  have hfinal : (1 - α) * M + (α / 4) * M < (1 - α / 2) * M := by
    have hdiff : (1 - α / 2) * M - ((1 - α) * M + (α / 4) * M) = (α * M) / 4 := by ring
    have hpos : 0 < (α * M) / 4 := by positivity
    linarith only [hdiff, hpos]
  change _ < (1 - α / 2) * M
  linarith only [htri, hterm1, hterm2, hterm3, hpart2, hpart13, hfinal]

end

end KolmogorovArnold
