module

public import KolmogorovArnold.BaireSpace
public import KolmogorovArnold.GridCovering
public import KolmogorovArnold.Prelims
public import KolmogorovArnold.Density

/-!
# The Kolmogorov–Arnold Representation Theorem

This file completes Kahane's Baire-category proof of the **Lorentz–Kolmogorov–Arnold
representation theorem** and derives the classical Kolmogorov (1957) form as well as the
version on arbitrary compact boxes `∏ p, [a p, b p]`.

## Main Theorems

- `kolmogorov_arnold_lorentz`: For every `n ≥ 1`, there exist positive reals `lam : Fin n → ℝ`
  summing to `1` and `2n + 1` strictly increasing continuous functions
  `φ : Fin (2 * n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)` taking values in `[0, 1]` such that every
  continuous `f : C(Fin n → Set.Icc (0 : ℝ) 1, ℝ)` is represented by a **single** continuous
  function `g : C(ℝ, ℝ)` as
  `f x = ∑ q, g (∑ p, lam p * φ q (x p))`.
- `kolmogorov_arnold_unitCube`: Formulation for functions `f : (Fin n → ℝ) → ℝ` continuous on
  the unit cube `[0, 1]^n`, with globally continuous strictly increasing inner functions
  `φ : Fin (2 * n + 1) → ℝ → ℝ` and a single globally continuous outer function `g : ℝ → ℝ`.
- `kolmogorov_arnold_classical`: Classical Kolmogorov (1957) form for all `n : ℕ`
  (`f x = ∑ q, Φ q (∑ p, ψ q p (x p))`).
- `kolmogorov_arnold_box`: Representation on any compact box `∏ p, [a p, b p]`.
-/

@[expose] public section

namespace KolmogorovArnold

noncomputable section

/-! ### Part 1: Existence of a Universal Inner Tuple via Baire Category -/

/-- A universal tuple `Φ : PhiSpace n` of strictly increasing continuous functions `[0, 1] → [0, 1]`
achieving uniform one-step contraction for EVERY `f : C(Fin n → UnitI, ℝ)`. -/
theorem exists_universal_phi {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ}
    (hlam_pos : ∀ p, 0 < lam p) (hlam_sum : ∑ p, lam p = 1) (hlam_li : LinearIndependent ℚ lam) :
    ∃ Φ : PhiSpace n,
      (∀ q : Fin (2 * n + 1), StrictMono (Φ q).1) ∧
      ∀ f : C(Fin n → UnitI, ℝ),
        ∃ g : C(ℝ, ℝ),
          (∀ t : ℝ, |g t| ≤ 2 * kahaneAlpha n * ‖f‖) ∧
          (∀ x : Fin n → UnitI,
            |f x - ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x)| ≤
              (1 - kahaneAlpha n / 4) * ‖f‖) := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(Fin n → UnitI, ℝ)
  have : Countable D := hD_count.to_subtype
  let ι₁ := { f : D // (f : C(Fin n → UnitI, ℝ)) ≠ 0 }
  let ι₂ := { p : ℚ × ℚ // (p.1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (p.2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ p.1 < p.2 }
  let S : ι₁ ⊕ ι₂ → Set (PhiSpace n)
    | Sum.inl f => goodOpenSet n lam f.1.1
    | Sum.inr p => strictMonoOpenSet n ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2.1⟩
  have hS_open : ∀ i, IsOpen (S i) := by
    rintro (f | p)
    · exact isOpen_goodOpenSet n hlam_pos hlam_sum f.1.1
    · exact isOpen_strictMonoOpenSet n _ _
  have hS_dense : ∀ i, Dense (S i) := by
    rintro (f | p)
    · exact dense_goodOpenSet hn hlam_li f.2
    · exact dense_strictMonoOpenSet n (show (p.1.1 : ℝ) < (p.1.2 : ℝ) by exact_mod_cast p.2.2.2)
  have hinter_dense : Dense (⋂ i, S i) := dense_iInter_of_isOpen hS_open hS_dense
  have hPhi_ne : Nonempty (PhiSpace n) :=
    ⟨fun _ => ⟨ContinuousMap.const UnitI 0, ⟨fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, zero_le_one⟩⟩⟩⟩
  obtain ⟨Φ, hΦ⟩ := hinter_dense.nonempty
  have hΦ_mem : ∀ i, Φ ∈ S i := Set.mem_iInter.mp hΦ
  refine ⟨Φ, ?_, ?_⟩
  · intro q
    refine strictMono_of_rat_lt (Φ q) fun a b ha hb hab => ?_
    exact hΦ_mem (Sum.inr ⟨(a, b), ha, hb, hab⟩) q
  · intro f
    by_cases hf : f = 0
    · subst hf
      exact ⟨0, fun t => by simp, fun x => by simp⟩
    · let M : ℝ := ‖f‖
      have hM_pos : 0 < M := norm_pos_iff.mpr hf
      let α : ℝ := kahaneAlpha n
      have hα_pos : 0 < α := kahaneAlpha_pos n
      have hα_le : α ≤ 1 := by
        dsimp [α, kahaneAlpha]
        have : (1 : ℝ) ≤ (2 * n + 1 : ℝ) := by
          have : (0 : ℝ) ≤ (2 * n : ℝ) := by positivity
          linarith
        exact div_le_one_of_le₀ this (by positivity)
      rw [Metric.dense_iff] at hD_dense
      obtain ⟨f₀, hf₀_dist, hf₀_D⟩ := hD_dense f (α * M / 8) (by positivity)
      rw [Metric.mem_ball, dist_eq_norm] at hf₀_dist
      have hdist_lt : ‖f₀ - f‖ < α * M / 8 := hf₀_dist
      have hf₀_ne : f₀ ≠ 0 := by
        intro h0
        rw [h0, zero_sub, norm_neg] at hdist_lt
        nlinarith
      have hf₀_norm_le : ‖f₀‖ ≤ (1 + α / 8) * M := by
        have htri : ‖f₀‖ ≤ ‖f₀ - f‖ + ‖f‖ := by
          simpa using norm_add_le (f₀ - f) f
        linarith
      have hgood : Φ ∈ goodOpenSet n lam f₀ := hΦ_mem (Sum.inl ⟨⟨f₀, hf₀_D⟩, hf₀_ne⟩)
      rcases hgood with ⟨g, hg_bd, hg_err⟩
      refine ⟨g, ?_, ?_⟩
      · intro t
        have h18 : 1 + α / 8 ≤ 2 := by linarith
        calc |g t| ≤ α * ‖f₀‖ := hg_bd t
          _ ≤ α * ((1 + α / 8) * M) := mul_le_mul_of_nonneg_left hf₀_norm_le (le_of_lt hα_pos)
          _ = (1 + α / 8) * (α * M) := by ring
          _ ≤ 2 * (α * M) := mul_le_mul_of_nonneg_right h18 (by positivity)
          _ = 2 * α * M := by ring
      · intro x
        have hfx_diff : |f x - f₀ x| ≤ ‖f₀ - f‖ := by
          rw [abs_sub_comm]
          exact ContinuousMap.norm_coe_le_norm (f₀ - f) x
        have htri :
            |f x - ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x)| ≤
              |f x - f₀ x| + |f₀ x - ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x)| := by
          have : f x - ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x) =
              (f x - f₀ x) + (f₀ x - ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x)) := by ring
          rw [this]
          exact abs_add_le _ _
        have h1 : |f₀ x - ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x)| < (1 - α / 2) * ‖f₀‖ :=
          hg_err x
        have h1' : (1 - α / 2) * ‖f₀‖ ≤ (1 - α / 2) * ((1 + α / 8) * M) :=
          mul_le_mul_of_nonneg_left hf₀_norm_le (by linarith)
        have hcoeff : α / 8 + (1 - α / 2) * (1 + α / 8) ≤ 1 - α / 4 := by
          have hdiff : (1 - α / 4) - (α / 8 + (1 - α / 2) * (1 + α / 8)) = α ^ 2 / 16 := by ring
          have hsq : 0 ≤ α ^ 2 := sq_nonneg α
          linarith only [hdiff, hsq]
        have hbound : α * M / 8 + (1 - α / 2) * ((1 + α / 8) * M) ≤ (1 - α / 4) * M := by
          calc α * M / 8 + (1 - α / 2) * ((1 + α / 8) * M)
              = (α / 8 + (1 - α / 2) * (1 + α / 8)) * M := by ring
            _ ≤ (1 - α / 4) * M := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hM_pos)
        change _ ≤ (1 - α / 4) * M
        linarith only [htri, hfx_diff, hdist_lt, h1, h1', hbound]

/-! ### Part 2: Geometric Series Iteration to Exact Representation -/

/-- Given a universal tuple `Φ` satisfying one-step contraction for every continuous function on
`Fin n → UnitI`, every `f : C(Fin n → UnitI, ℝ)` admits an exact single-outer-function
representation `f x = ∑ q, g (sumPhi n lam Φ q x)`. -/
theorem exists_outer_of_universal {n : ℕ} {lam : Fin n → ℝ} {Φ : PhiSpace n}
    (hstep : ∀ f : C(Fin n → UnitI, ℝ),
      ∃ g : C(ℝ, ℝ),
        (∀ t : ℝ, |g t| ≤ 2 * kahaneAlpha n * ‖f‖) ∧
        (∀ x : Fin n → UnitI,
          |f x - ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x)| ≤
            (1 - kahaneAlpha n / 4) * ‖f‖))
    (f : C(Fin n → UnitI, ℝ)) :
    ∃ g : C(ℝ, ℝ),
      ∀ x : Fin n → UnitI, f x = ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x) := by
  classical
  let α : ℝ := kahaneAlpha n
  have hα_pos : 0 < α := kahaneAlpha_pos n
  have hα_le : α ≤ 1 := by
    dsimp [α, kahaneAlpha]
    have : (1 : ℝ) ≤ (2 * n + 1 : ℝ) := by
      have : (0 : ℝ) ≤ (2 * n : ℝ) := by positivity
      linarith
    exact div_le_one_of_le₀ this (by positivity)
  let ρ : ℝ := 1 - α / 4
  have hρ_nonneg : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ_lt_one : ρ < 1 := by dsimp [ρ]; linarith
  let sumComp (g : C(ℝ, ℝ)) : C(Fin n → UnitI, ℝ) :=
    ⟨fun x => ∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x), by
      have hq : ∀ q : Fin (2 * n + 1), Continuous fun x => g (sumPhi n lam Φ q x) :=
        fun q => g.continuous.comp (continuous_sumPhi n lam Φ q)
      fun_prop⟩
  let pickG (r : C(Fin n → UnitI, ℝ)) : C(ℝ, ℝ) := Classical.choose (hstep r)
  have hpickG_bd : ∀ r t, |pickG r t| ≤ 2 * α * ‖r‖ :=
    fun r => (Classical.choose_spec (hstep r)).1
  have hpickG_err : ∀ r, ‖r - sumComp (pickG r)‖ ≤ ρ * ‖r‖ := by
    intro r
    rw [ContinuousMap.norm_le _ (mul_nonneg hρ_nonneg (norm_nonneg r))]
    intro x
    exact (Classical.choose_spec (hstep r)).2 x
  let rem : ℕ → C(Fin n → UnitI, ℝ) :=
    Nat.rec f (fun _ prev => prev - sumComp (pickG prev))
  let gSeq (k : ℕ) : C(ℝ, ℝ) := pickG (rem k)
  have hrem_norm : ∀ k : ℕ, ‖rem k‖ ≤ ρ ^ k * ‖f‖ := by
    intro k
    induction k with
    | zero => simp [rem]
    | succ k ih =>
      calc ‖rem (k + 1)‖ = ‖rem k - sumComp (pickG (rem k))‖ := rfl
        _ ≤ ρ * ‖rem k‖ := hpickG_err (rem k)
        _ ≤ ρ * (ρ ^ k * ‖f‖) := mul_le_mul_of_nonneg_left ih hρ_nonneg
        _ = ρ ^ (k + 1) * ‖f‖ := by rw [pow_succ']; ring
  have hgSeq_bd : ∀ k : ℕ, ∀ t : ℝ, ‖gSeq k t‖ ≤ (2 * α * ‖f‖) * ρ ^ k := by
    intro k t
    rw [Real.norm_eq_abs]
    calc |gSeq k t| ≤ 2 * α * ‖rem k‖ := hpickG_bd (rem k) t
      _ ≤ 2 * α * (ρ ^ k * ‖f‖) := mul_le_mul_of_nonneg_left (hrem_norm k) (by positivity)
      _ = (2 * α * ‖f‖) * ρ ^ k := by ring
  have hgeom : Summable fun k : ℕ => (2 * α * ‖f‖) * ρ ^ k :=
    (summable_geometric_of_lt_one hρ_nonneg hρ_lt_one).mul_left (2 * α * ‖f‖)
  have hg_cont : Continuous fun t : ℝ => ∑' k : ℕ, gSeq k t :=
    continuous_tsum (fun k => (gSeq k).continuous) hgeom hgSeq_bd
  let g : C(ℝ, ℝ) := ⟨fun t => ∑' k : ℕ, gSeq k t, hg_cont⟩
  have hg_summable : ∀ t : ℝ, Summable fun k : ℕ => gSeq k t := fun t =>
    Summable.of_norm_bounded hgeom (fun k => hgSeq_bd k t)
  refine ⟨g, fun x => ?_⟩
  have htel : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (∑ q : Fin (2 * n + 1), gSeq k (sumPhi n lam Φ q x)) =
        f x - rem N x := by
    intro N
    induction N with
    | zero => simp [rem]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      change (f x - rem N x) + sumComp (pickG (rem N)) x = f x - (rem N x - sumComp (pickG (rem N)) x)
      ring
  have hhasSum : HasSum (fun k : ℕ => ∑ q : Fin (2 * n + 1), gSeq k (sumPhi n lam Φ q x))
      (∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x)) := by
    refine hasSum_sum fun q _ => (hg_summable (sumPhi n lam Φ q x)).hasSum
  have htend_g : Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, ∑ q : Fin (2 * n + 1), gSeq k (sumPhi n lam Φ q x))
      Filter.atTop (nhds (∑ q : Fin (2 * n + 1), g (sumPhi n lam Φ q x))) :=
    hhasSum.tendsto_sum_nat
  have htend_rem : Filter.Tendsto (fun N : ℕ => rem N x) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun N => ρ ^ N * ‖f‖) (fun N => ?_) ?_
    · rw [Real.norm_eq_abs]
      exact le_trans (ContinuousMap.norm_coe_le_norm (rem N) x) (hrem_norm N)
    · have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt_one
      simpa using hpow.mul_const ‖f‖
  have htend_f : Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, ∑ q : Fin (2 * n + 1), gSeq k (sumPhi n lam Φ q x))
      Filter.atTop (nhds (f x)) := by
    simp_rw [htel]
    simpa using tendsto_const_nhds.sub htend_rem
  exact tendsto_nhds_unique htend_f htend_g

/-! ### Part 3: Main Statements of the Kolmogorov–Arnold Representation Theorem -/

/-- **Lorentz–Kolmogorov–Arnold Representation Theorem (on `[0, 1]^n`)**:
For every dimension `n ≥ 1`, there exist positive weights `lam : Fin n → ℝ` summing to `1` and
`2n + 1` strictly increasing continuous functions `φ : Fin (2 * n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)`
taking values in `[0, 1]` such that every continuous `f : C(Fin n → Set.Icc (0 : ℝ) 1, ℝ)` admits
a representation using a **single** continuous function `g : C(ℝ, ℝ)`:
`f x = ∑ q, g (∑ p, lam p * φ q (x p))`. -/
theorem kolmogorov_arnold_lorentz (n : ℕ) (hn : 1 ≤ n) :
    ∃ (lam : Fin n → ℝ) (φ : Fin (2 * n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)),
      (∀ p, 0 < lam p) ∧ (∑ p, lam p = 1) ∧
      (∀ q, StrictMono (φ q)) ∧ (∀ q x, φ q x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ f : C(Fin n → Set.Icc (0 : ℝ) 1, ℝ),
        ∃ g : C(ℝ, ℝ),
          ∀ x : Fin n → Set.Icc (0 : ℝ) 1,
            f x = ∑ q : Fin (2 * n + 1), g (∑ p : Fin n, lam p * φ q (x p)) := by
  obtain ⟨lam, hlam_pos, hlam_sum, hlam_li⟩ := exists_pos_linearIndependent_sum_one hn
  obtain ⟨Φ, hΦ_strict, hΦ_step⟩ := exists_universal_phi hn hlam_pos hlam_sum hlam_li
  refine ⟨lam, fun q => (Φ q).1, hlam_pos, hlam_sum, hΦ_strict, fun q x => (Φ q).2.2 x, ?_⟩
  intro f
  exact exists_outer_of_universal hΦ_step f

/-- Strictly increasing continuous extension of `φ : C(UnitI, ℝ)` to all of `ℝ`. -/
def extendStrictMono (φ : C(UnitI, ℝ)) (t : ℝ) : ℝ :=
  φ (clampUnit t) + min 0 t + max 0 (t - 1)

theorem extendStrictMono_continuous (φ : C(UnitI, ℝ)) : Continuous (extendStrictMono φ) := by
  unfold extendStrictMono
  have h1 : Continuous fun t => φ (clampUnit t) := φ.continuous.comp continuous_clampUnit
  fun_prop

theorem extendStrictMono_of_mem (φ : C(UnitI, ℝ)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    extendStrictMono φ t = φ ⟨t, ht⟩ := by
  unfold extendStrictMono
  have hu : clampUnit t = ⟨t, ht⟩ := Subtype.ext (clampUnit_of_mem ht)
  rw [hu, min_eq_left ht.1, max_eq_left (by linarith [ht.2] : t - 1 ≤ 0)]
  ring

theorem extendStrictMono_strictMono {φ : C(UnitI, ℝ)} (hφ : StrictMono φ) :
    StrictMono (extendStrictMono φ) := by
  intro t₁ t₂ hlt
  unfold extendStrictMono
  have hu_le : clampUnit t₁ ≤ clampUnit t₂ := clampUnit_monotone (le_of_lt hlt)
  have hφ_le : φ (clampUnit t₁) ≤ φ (clampUnit t₂) := hφ.monotone hu_le
  have hmin_le : min 0 t₁ ≤ min 0 t₂ := min_le_min le_rfl (le_of_lt hlt)
  have hmax_le : max 0 (t₁ - 1) ≤ max 0 (t₂ - 1) := max_le_max le_rfl (by linarith)
  by_cases ht1 : t₁ < 0
  · have hmin_lt : min 0 t₁ < min 0 t₂ := by
      rw [min_eq_right (le_of_lt ht1)]; exact lt_min ht1 hlt
    linarith
  · push Not at ht1
    by_cases ht2 : t₂ ≤ 1
    · have hu1 : (clampUnit t₁ : ℝ) = t₁ := clampUnit_of_mem ⟨ht1, le_trans (le_of_lt hlt) ht2⟩
      have hu2 : (clampUnit t₂ : ℝ) = t₂ := clampUnit_of_mem ⟨le_trans ht1 (le_of_lt hlt), ht2⟩
      have hu_lt : clampUnit t₁ < clampUnit t₂ := by
        show (clampUnit t₁ : ℝ) < (clampUnit t₂ : ℝ); rw [hu1, hu2]; exact hlt
      have hφ_lt : φ (clampUnit t₁) < φ (clampUnit t₂) := hφ hu_lt
      linarith
    · push Not at ht2
      have hmax_lt : max 0 (t₁ - 1) < max 0 (t₂ - 1) := by
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ t₂ - 1)]
        exact max_lt (by linarith) (by linarith)
      linarith

/-- **Lorentz–Kolmogorov–Arnold Theorem on `[0, 1]^n ⊆ ℝ^n`** with globally continuous, strictly
increasing real functions `φ_q : ℝ → ℝ` and a single globally continuous outer function
`g : ℝ → ℝ`. -/
theorem kolmogorov_arnold_unitCube (n : ℕ) (hn : 1 ≤ n) :
    ∃ (lam : Fin n → ℝ) (φ : Fin (2 * n + 1) → ℝ → ℝ),
      (∀ p, 0 < lam p) ∧ (∑ p, lam p = 1) ∧
      (∀ q, Continuous (φ q)) ∧ (∀ q, StrictMono (φ q)) ∧
      ∀ f : (Fin n → ℝ) → ℝ,
        ContinuousOn f (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) →
        ∃ g : ℝ → ℝ, Continuous g ∧
          ∀ x : Fin n → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
            f x = ∑ q : Fin (2 * n + 1), g (∑ p : Fin n, lam p * φ q (x p)) := by
  obtain ⟨lam, φ₀, hlam_pos, hlam_sum, hφ₀_strict, _, hrep⟩ := kolmogorov_arnold_lorentz n hn
  refine ⟨lam, fun q => extendStrictMono (φ₀ q), hlam_pos, hlam_sum,
    fun q => extendStrictMono_continuous (φ₀ q),
    fun q => extendStrictMono_strictMono (hφ₀_strict q), ?_⟩
  intro f hf
  let fUnit : C(Fin n → UnitI, ℝ) :=
    ⟨fun x => f (fun p => (x p : ℝ)), by
      have hmap : Continuous (fun x : Fin n → UnitI => fun p => (x p : ℝ)) :=
        continuous_pi fun p => continuous_subtype_val.comp (continuous_apply p)
      exact hf.comp_continuous hmap fun x p _ => (x p).2⟩
  obtain ⟨g, hg⟩ := hrep fUnit
  refine ⟨g, g.continuous, fun x hx => ?_⟩
  let xU : Fin n → UnitI := fun p => ⟨x p, hx p⟩
  have h1 := hg xU
  change f x = ∑ q : Fin (2 * n + 1), g (∑ p : Fin n, lam p * φ₀ q (xU p)) at h1
  rw [h1]
  refine Finset.sum_congr rfl fun q _ => congrArg g ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only
  rw [extendStrictMono_of_mem (φ₀ q) (hx p)]

/-- **Classical Kolmogorov–Arnold Representation Theorem (1957)** for all dimensions `n : ℕ`:
There exist globally continuous, strictly increasing functions `ψ : Fin (2 * n + 1) → Fin n → ℝ → ℝ`
such that every function `f : (Fin n → ℝ) → ℝ` continuous on `[0, 1]^n` can be written as
`f x = ∑ q, Φ q (∑ p, ψ q p (x p))` with globally continuous `Φ q : ℝ → ℝ`. -/
theorem kolmogorov_arnold_classical (n : ℕ) :
    ∃ ψ : Fin (2 * n + 1) → Fin n → ℝ → ℝ,
      (∀ q p, Continuous (ψ q p)) ∧ (∀ q p, StrictMono (ψ q p)) ∧
      ∀ f : (Fin n → ℝ) → ℝ,
        ContinuousOn f (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) →
        ∃ Φ : Fin (2 * n + 1) → ℝ → ℝ,
          (∀ q, Continuous (Φ q)) ∧
          ∀ x : Fin n → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
            f x = ∑ q : Fin (2 * n + 1), Φ q (∑ p : Fin n, ψ q p (x p)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ p => p.elim0, fun _ p => p.elim0, fun _ p => p.elim0, ?_⟩
    intro f _
    refine ⟨fun _ _ => f Fin.elim0, fun _ => continuous_const, fun x _ => ?_⟩
    have hx : x = Fin.elim0 := funext fun p => p.elim0
    subst hx
    simp
  · obtain ⟨lam, φ, hlam_pos, _, hφ_cont, hφ_strict, hrep⟩ := kolmogorov_arnold_unitCube n hn
    refine ⟨fun q p t => lam p * φ q t,
      fun q p => Continuous.mul continuous_const (hφ_cont q),
      fun q p t₁ t₂ hlt => mul_lt_mul_of_pos_left (hφ_strict q hlt) (hlam_pos p), ?_⟩
    intro f hf
    obtain ⟨g, hg_cont, hg_eq⟩ := hrep f hf
    exact ⟨fun _ => g, fun _ => hg_cont, hg_eq⟩

/-- **Kolmogorov–Arnold Representation Theorem on an Arbitrary Compact Box** `∏ p, [a p, b p]`:
By affine rescaling of each coordinate, the Lorentz–Kolmogorov–Arnold representation holds on
any nondegenerate compact box in `ℝ^n` (`n ≥ 1`). -/
theorem kolmogorov_arnold_box (n : ℕ) (hn : 1 ≤ n) (a b : Fin n → ℝ) (hab : ∀ p, a p < b p) :
    ∃ (lam : Fin n → ℝ) (ψ : Fin (2 * n + 1) → Fin n → ℝ → ℝ),
      (∀ p, 0 < lam p) ∧ (∑ p, lam p = 1) ∧
      (∀ q p, Continuous (ψ q p)) ∧ (∀ q p, StrictMono (ψ q p)) ∧
      ∀ f : (Fin n → ℝ) → ℝ,
        ContinuousOn f (Set.pi Set.univ fun p => Set.Icc (a p) (b p)) →
        ∃ g : ℝ → ℝ, Continuous g ∧
          ∀ x : Fin n → ℝ, (∀ p, x p ∈ Set.Icc (a p) (b p)) →
            f x = ∑ q : Fin (2 * n + 1), g (∑ p : Fin n, lam p * ψ q p (x p)) := by
  obtain ⟨lam, φ, hlam_pos, hlam_sum, hφ_cont, hφ_strict, hrep⟩ := kolmogorov_arnold_unitCube n hn
  let toUnit : Fin n → ℝ → ℝ := fun p t => (t - a p) / (b p - a p)
  let fromUnit : (Fin n → ℝ) → (Fin n → ℝ) := fun u p => a p + (b p - a p) * u p
  refine ⟨lam, fun q p t => φ q (toUnit p t), hlam_pos, hlam_sum,
    fun q p => (hφ_cont q).comp (by unfold toUnit; fun_prop),
    fun q p t₁ t₂ hlt => hφ_strict q (div_lt_div_of_pos_right (by linarith) (sub_pos.mpr (hab p))), ?_⟩
  intro f hf
  have hfrom_cont : Continuous fromUnit :=
    continuous_pi fun p => Continuous.add continuous_const
      (Continuous.mul continuous_const (continuous_apply p))
  have hf_unit : ContinuousOn (f ∘ fromUnit) (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) := by
    refine hf.comp hfrom_cont.continuousOn fun u hu p _ => ?_
    have hp := hu p (Set.mem_univ p)
    have hpos : 0 < b p - a p := sub_pos.mpr (hab p)
    dsimp [fromUnit]
    constructor <;> nlinarith [hp.1, hp.2]
  obtain ⟨g, hg_cont, hg_eq⟩ := hrep (f ∘ fromUnit) hf_unit
  refine ⟨g, hg_cont, fun x hx => ?_⟩
  let u : Fin n → ℝ := fun p => toUnit p (x p)
  have hu : ∀ p, u p ∈ Set.Icc (0 : ℝ) 1 := by
    intro p
    have hpos : 0 < b p - a p := sub_pos.mpr (hab p)
    have hxp := hx p
    dsimp [u, toUnit]
    exact ⟨div_nonneg (sub_nonneg.mpr hxp.1) (le_of_lt hpos),
           (div_le_one hpos).mpr (by linarith [hxp.2])⟩
  have hfrom_u : fromUnit u = x := by
    funext p
    have hne : b p - a p ≠ 0 := ne_of_gt (sub_pos.mpr (hab p))
    dsimp [fromUnit, u, toUnit]
    field_simp
    ring
  have heq := hg_eq u hu
  change f (fromUnit u) = _ at heq
  rwa [hfrom_u] at heq

end

end KolmogorovArnold
