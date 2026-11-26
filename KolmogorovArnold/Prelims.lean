module

public import KolmogorovArnold.BaireSpace
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Analytical and Linear-Algebraic Preliminaries for Kahane's Proof

This file establishes four self-contained building blocks used in the Kahane–Lorentz Baire
category proof of the Kolmogorov–Arnold representation theorem:

1. `exists_pos_linearIndependent_sum_one`: For every `n ≥ 1`, there exist `ℚ`-linearly independent
   positive reals `λ : Fin n → ℝ` summing to `1`.
2. `exists_distinct_rationals_in_intervals`: Given finitely many nonempty open real intervals, one
   can select pairwise distinct rationals lying inside each interval.
3. `exists_continuous_interp`: Continuous piecewise-linear interpolation via tent functions on any
   finite set of real points, preserving the sup-norm bound `M`.
4. `monotoneRampFun`: Continuous monotone `[0, 1]`-valued function constructed as a sum of clamped
   linear ramps that takes prescribed constant values `r_j` on disjoint closed intervals `[a_j, b_j]`.
-/

@[expose] public section

namespace KolmogorovArnold

noncomputable section

/-! ### Part 1: Positive `ℚ`-Linearly Independent Weights Summing to 1 -/

/-- Every countable subset of `ℝ` misses some strictly positive real number (via Baire category). -/
theorem exists_pos_not_mem_of_countable {s : Set ℝ} (hs : s.Countable) :
    ∃ x : ℝ, 0 < x ∧ x ∉ s := by
  have : Countable s := hs.to_subtype
  have hdense : Dense (⋂ y : s, ({(y : ℝ)}ᶜ : Set ℝ)) := by
    refine dense_iInter_of_isOpen (fun y => isClosed_singleton.isOpen_compl) fun y => ?_
    rw [Metric.dense_iff]
    intro z ε hε
    by_cases hzy : z = (y : ℝ)
    · refine ⟨z + ε / 2, ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq]
        simp [abs_of_pos (half_pos hε), half_lt_self hε]
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith
    · exact ⟨z, Metric.mem_ball_self hε, hzy⟩
  have hne : (Set.Ioi (0 : ℝ) ∩ ⋂ y : s, ({(y : ℝ)}ᶜ : Set ℝ)).Nonempty :=
    hdense.inter_open_nonempty (Set.Ioi 0) isOpen_Ioi ⟨1, one_pos⟩
  rcases hne with ⟨x, hx_pos, hx_inter⟩
  refine ⟨x, hx_pos, fun hxs => ?_⟩
  have hnot := Set.mem_iInter.mp hx_inter ⟨x, hxs⟩
  exact hnot rfl

/-- The `ℚ`-linear span of finitely many reals is countable. -/
private theorem countable_span_rat_range {k : ℕ} (v : Fin k → ℝ) :
    ((Submodule.span ℚ (Set.range v) : Submodule ℚ ℝ) : Set ℝ).Countable := by
  let f : (Fin k → ℚ) → ℝ := fun c => ∑ i : Fin k, (c i : ℝ) * v i
  have hsub : ((Submodule.span ℚ (Set.range v) : Submodule ℚ ℝ) : Set ℝ) ⊆ Set.range f := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      refine ⟨fun j => if j = i then 1 else 0, ?_⟩
      simp only [f, apply_ite ((↑) : ℚ → ℝ), Rat.cast_one, Rat.cast_zero, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    | zero =>
      exact ⟨0, by simp [f]⟩
    | add y z _ _ ihy ihz =>
      rcases ihy with ⟨cy, rfl⟩
      rcases ihz with ⟨cz, rfl⟩
      refine ⟨cy + cz, ?_⟩
      simp only [f, Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]
    | smul q y _ ihy =>
      rcases ihy with ⟨cy, rfl⟩
      refine ⟨fun i => q * cy i, ?_⟩
      simp only [f, Rat.cast_mul, mul_assoc, ← Finset.mul_sum]
      rfl
  exact (Set.countable_range f).mono hsub

/-- Inductively construct `k` positive reals linearly independent over `ℚ`. -/
private theorem exists_pos_linearIndependent_rat :
    ∀ k : ℕ, ∃ v : Fin k → ℝ, (∀ i, 0 < v i) ∧ LinearIndependent ℚ v
  | 0 => ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  | k + 1 => by
    obtain ⟨v, hv_pos, hv_li⟩ := exists_pos_linearIndependent_rat k
    obtain ⟨x, hx_pos, hx_not⟩ := exists_pos_not_mem_of_countable (countable_span_rat_range v)
    refine ⟨Fin.snoc v x, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hx_pos
      · intro j; simpa using hv_pos j
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_castSucc] at hg
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
      have hlast : g (Fin.last k) = 0 := by
        by_contra hne
        have hmem : x ∈ Submodule.span ℚ (Set.range v) := by
          have hx_eq : x = ∑ i : Fin k, (-(g i.castSucc / g (Fin.last k))) • v i := by
            have h1 : (g (Fin.last k) : ℝ) * x = - ∑ i : Fin k, (g i.castSucc : ℝ) * v i := by
              have hg' : (∑ i : Fin k, (g i.castSucc : ℝ) * v i) + (g (Fin.last k) : ℝ) * x = 0 := by
                simpa [Rat.smul_def] using hg
              linarith
            have hneR : (g (Fin.last k) : ℝ) ≠ 0 := by exact_mod_cast hne
            have h2 : x = (-(∑ i : Fin k, (g i.castSucc : ℝ) * v i)) / (g (Fin.last k) : ℝ) := by
              rw [eq_div_iff hneR, mul_comm]; linarith
            rw [h2, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Rat.smul_def, Rat.cast_neg, Rat.cast_div]
            ring
          rw [hx_eq]
          refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
          exact Submodule.subset_span ⟨i, rfl⟩
        exact hx_not hmem
      rw [hlast, zero_smul, add_zero] at hg
      have hinit := (Fintype.linearIndependent_iff.1 hv_li) (fun i => g i.castSucc) hg
      intro i
      refine Fin.lastCases hlast (fun j => hinit j) i

/-- For every `n ≥ 1`, there exist strictly positive `ℚ`-linearly independent weights
`lam : Fin n → ℝ` summing to `1`. -/
theorem exists_pos_linearIndependent_sum_one {n : ℕ} (hn : 1 ≤ n) :
    ∃ lam : Fin n → ℝ, (∀ p, 0 < lam p) ∧ (∑ p, lam p = 1) ∧ LinearIndependent ℚ lam := by
  obtain ⟨v, hv_pos, hv_li⟩ := exists_pos_linearIndependent_rat n
  let S : ℝ := ∑ p : Fin n, v p
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun p _ => hv_pos p) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨fun p => v p / S, ?_, ?_, ?_⟩
  · intro p; exact div_pos (hv_pos p) hS_pos
  · rw [← Finset.sum_div, div_self (ne_of_gt hS_pos)]
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ i : Fin n, g i • v i = 0 := by
      have h1 : (∑ i : Fin n, (g i : ℝ) * (v i / S)) = 0 := by simpa [Rat.smul_def] using hg
      have h2 : (∑ i : Fin n, (g i : ℝ) * v i) / S = 0 := by
        rw [Finset.sum_div]
        simpa [mul_div_assoc] using h1
      have h3 : (∑ i : Fin n, (g i : ℝ) * v i) = 0 := (div_eq_zero_iff.mp h2).resolve_right (ne_of_gt hS_pos)
      simpa [Rat.smul_def] using h3
    exact (Fintype.linearIndependent_iff.1 hv_li) g hg'

/-! ### Part 2: Pairwise Distinct Rationals in Open Intervals -/

/-- Given finitely many nonempty open intervals `(lo i, hi i)`, we can pick pairwise distinct
rationals `r i` with `lo i < r i < hi i`. -/
theorem exists_distinct_rationals_in_intervals {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lo hi : ι → ℝ) (h : ∀ i, lo i < hi i) :
    ∃ r : ι → ℚ, Function.Injective r ∧ ∀ i, lo i < (r i : ℝ) ∧ (r i : ℝ) < hi i := by
  classical
  have hfin : ∀ s : Finset ι, ∃ r : ι → ℚ,
      Set.InjOn r s ∧ ∀ i ∈ s, lo i < (r i : ℝ) ∧ (r i : ℝ) < hi i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨r₀, hinj, hmem⟩ := ih
      let below : Finset ℚ := (s.image r₀).filter fun q => (q : ℝ) < hi a
      let m : ℝ := if hb : below.Nonempty then max (lo a) ((below.max' hb : ℚ) : ℝ) else lo a
      have hm_ge : lo a ≤ m := by
        dsimp [m]; split_ifs with hb
        · exact le_max_left _ _
        · exact le_rfl
      have hm_lt : m < hi a := by
        dsimp [m]; split_ifs with hb
        · refine max_lt (h a) ?_
          have hbm := Finset.max'_mem below hb
          exact (Finset.mem_filter.mp hbm).2
        · exact h a
      obtain ⟨q, hmq, hqhi⟩ := exists_rat_btwn hm_lt
      have hq_not : ∀ i ∈ s, r₀ i ≠ q := by
        intro i hi heq
        have hq_below : q ∈ below := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_image.mpr ⟨i, hi, heq⟩, hqhi⟩
        have hb : below.Nonempty := ⟨q, hq_below⟩
        have hq_le : (q : ℝ) ≤ m := by
          dsimp [m]; simp only [hb, ↓reduceDIte]
          refine le_trans ?_ (le_max_right _ _)
          exact_mod_cast Finset.le_max' below q hq_below
        linarith
      refine ⟨Function.update r₀ a q, ?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · exfalso
          have hne : y ≠ x := by rintro rfl; exact ha hy
          rw [Function.update_self, Function.update_of_ne hne] at hxy
          exact hq_not y hy hxy.symm
        · exfalso
          have hne : x ≠ y := by rintro rfl; exact ha hx
          rw [Function.update_self, Function.update_of_ne hne] at hxy
          exact hq_not x hx hxy
        · have hne1 : x ≠ a := by rintro rfl; exact ha hx
          have hne2 : y ≠ a := by rintro rfl; exact ha hy
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2] at hxy
          exact hinj hx hy hxy
      · intro i hi
        simp only [Finset.mem_insert] at hi
        rcases hi with rfl | hi
        · simp only [Function.update_self]
          exact ⟨lt_of_le_of_lt hm_ge hmq, hqhi⟩
        · have hne : i ≠ a := by rintro rfl; exact ha hi
          rw [Function.update_of_ne hne]
          exact hmem i hi
  obtain ⟨r, hinj, hmem⟩ := hfin Finset.univ
  exact ⟨r, fun x y hxy => hinj (Finset.mem_univ x) (Finset.mem_univ y) hxy,
    fun i => hmem i (Finset.mem_univ i)⟩

/-! ### Part 3: Bounded Continuous Interpolation via Tent Functions -/

/-- Given a finite set `s : Finset ℝ` and values bounded by `M ≥ 0`, there exists a continuous
function `g : C(ℝ, ℝ)` interpolating `val` on `s` and bounded everywhere by `M`. -/
theorem exists_continuous_interp (s : Finset ℝ) (val : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hval : ∀ y ∈ s, |val y| ≤ M) :
    ∃ g : C(ℝ, ℝ), (∀ y ∈ s, g y = val y) ∧ (∀ t : ℝ, |g t| ≤ M) := by
  classical
  let diffs : Finset (ℝ × ℝ) := (s ×ˢ s).filter fun p => p.1 ≠ p.2
  let δ : ℝ :=
    if h : diffs.Nonempty then
      (diffs.image fun p => |p.1 - p.2|).min' (h.image _) / 2
    else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with h
    · apply half_pos
      have hm := Finset.min'_mem (diffs.image fun p => |p.1 - p.2|) (h.image _)
      rcases Finset.mem_image.mp hm with ⟨p, hp, heq⟩
      rw [← heq]
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
    · exact one_pos
  have hδ_sep : ∀ y₁ ∈ s, ∀ y₂ ∈ s, y₁ ≠ y₂ → 2 * δ ≤ |y₁ - y₂| := by
    intro y₁ hy₁ y₂ hy₂ hne
    have hp : (y₁, y₂) ∈ diffs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy₁, hy₂⟩, hne⟩
    have hne_d : diffs.Nonempty := ⟨(y₁, y₂), hp⟩
    dsimp [δ]
    simp only [hne_d, ↓reduceDIte]
    have hle := Finset.min'_le (diffs.image fun p => |p.1 - p.2|) |y₁ - y₂|
      (Finset.mem_image.mpr ⟨(y₁, y₂), hp, rfl⟩)
    linarith
  let tent : ℝ → ℝ → ℝ := fun y t => max 0 (1 - |t - y| / δ)
  let g : C(ℝ, ℝ) :=
    ⟨fun t => ∑ y ∈ s, val y * tent y t, by
      dsimp [tent]
      fun_prop⟩
  have htent_nonneg : ∀ y t, 0 ≤ tent y t := fun y t => le_max_left _ _
  have htent_le_one : ∀ y t, tent y t ≤ 1 := fun y t => by
    dsimp [tent]
    refine max_le zero_le_one ?_
    have : 0 ≤ |t - y| / δ := div_nonneg (abs_nonneg _) (le_of_lt hδ_pos)
    linarith
  have htent_zero : ∀ y t, δ ≤ |t - y| → tent y t = 0 := fun y t h => by
    dsimp [tent]
    rw [max_eq_left]
    have : 1 ≤ |t - y| / δ := (one_le_div hδ_pos).mpr h
    linarith
  refine ⟨g, ?_, ?_⟩
  · intro y hy
    change ∑ y' ∈ s, val y' * tent y' y = val y
    rw [Finset.sum_eq_single y]
    · simp [tent]
    · intro y' hy' hne
      have hsep : 2 * δ ≤ |y - y'| := hδ_sep y hy y' hy' hne.symm
      rw [htent_zero y' y (by linarith), mul_zero]
    · intro hy_abs; exact (hy_abs hy).elim
  · intro t
    change |∑ y ∈ s, val y * tent y t| ≤ M
    by_cases hex : ∃ y ∈ s, |t - y| < δ
    · rcases hex with ⟨y₀, hy₀, hlt⟩
      rw [Finset.sum_eq_single y₀]
      · rw [abs_mul, abs_of_nonneg (htent_nonneg y₀ t)]
        calc |val y₀| * tent y₀ t ≤ M * 1 :=
              mul_le_mul (hval y₀ hy₀) (htent_le_one y₀ t) (htent_nonneg y₀ t) hM
          _ = M := mul_one M
      · intro y' hy' hne
        have hsep := hδ_sep y₀ hy₀ y' hy' hne.symm
        have htri : |y₀ - y'| ≤ |t - y₀| + |t - y'| := by
          calc |y₀ - y'| = |(y₀ - t) + (t - y')| := by ring_nf
            _ ≤ |y₀ - t| + |t - y'| := abs_add_le _ _
            _ = |t - y₀| + |t - y'| := by rw [abs_sub_comm]
        rw [htent_zero y' t (by linarith), mul_zero]
      · intro hy_abs; exact (hy_abs hy₀).elim
    · push Not at hex
      have hzero : ∑ y ∈ s, val y * tent y t = 0 :=
        Finset.sum_eq_zero fun y hy => by rw [htent_zero y t (hex y hy), mul_zero]
      rw [hzero, abs_zero]
      exact hM

/-! ### Part 4: Clamped-Ramp Monotone Step Interpolation -/

/-- Single clamped linear ramp rising from `0` on `(-∞, u]` to `1` on `[v, ∞)`. -/
def clampedRamp (u v : ℝ) (t : ℝ) : ℝ :=
  max 0 (min 1 ((t - u) / (v - u)))

theorem clampedRamp_continuous (u v : ℝ) : Continuous (clampedRamp u v) := by
  unfold clampedRamp
  fun_prop

theorem clampedRamp_monotone {u v : ℝ} (huv : u < v) : Monotone (clampedRamp u v) := by
  intro t₁ t₂ hle
  unfold clampedRamp
  have hpos : 0 < v - u := sub_pos.mpr huv
  have hdiv : (t₁ - u) / (v - u) ≤ (t₂ - u) / (v - u) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
  exact max_le_max le_rfl (min_le_min le_rfl hdiv)

theorem clampedRamp_mem_Icc (u v t : ℝ) : clampedRamp u v t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clampedRamp
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clampedRamp_eq_zero {u v t : ℝ} (huv : u < v) (ht : t ≤ u) :
    clampedRamp u v t = 0 := by
  unfold clampedRamp
  have h1 : (t - u) / (v - u) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [min_eq_right (le_trans h1 zero_le_one), max_eq_left h1]

theorem clampedRamp_eq_one {u v t : ℝ} (huv : u < v) (ht : v ≤ t) :
    clampedRamp u v t = 1 := by
  unfold clampedRamp
  have h1 : 1 ≤ (t - u) / (v - u) := (one_le_div (sub_pos.mpr huv)).mpr (by linarith)
  rw [min_eq_left h1, max_eq_right zero_le_one]

/-- Continuous monotone function constructed as a sum of clamped ramps, constant with value `r j`
on each closed interval `[a j, b j]`. -/
def monotoneRampFun (L : ℕ) (a b r : Fin (L + 1) → ℝ) : C(ℝ, ℝ) :=
  ⟨fun t => r 0 + ∑ k : Fin L, (r k.succ - r k.castSucc) * clampedRamp (b k.castSucc) (a k.succ) t,
   by
     have hcont : ∀ k : Fin L, Continuous fun t =>
         (r k.succ - r k.castSucc) * clampedRamp (b k.castSucc) (a k.succ) t :=
       fun k => Continuous.mul continuous_const (clampedRamp_continuous _ _)
     fun_prop⟩

theorem monotoneRampFun_monotone {L : ℕ} {a b r : Fin (L + 1) → ℝ}
    (hgap : ∀ k : Fin L, b k.castSucc < a k.succ)
    (hr : Monotone r) : Monotone (monotoneRampFun L a b r) := by
  intro t₁ t₂ hle
  change r 0 + ∑ k : Fin L, _ ≤ r 0 + ∑ k : Fin L, _
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
  have hdiff : 0 ≤ r k.succ - r k.castSucc :=
    sub_nonneg.mpr (hr (Fin.castSucc_le_succ k))
  exact mul_le_mul_of_nonneg_left (clampedRamp_monotone (hgap k) hle) hdiff

private theorem sum_succ_sub_castSucc {L : ℕ} (r : Fin (L + 1) → ℝ) :
    ∀ j : Fin (L + 1),
      r 0 + ∑ k : Fin L, (if k.val < j.val then r k.succ - r k.castSucc else 0) = r j := by
  intro ⟨j, hj⟩
  induction j with
  | zero =>
    simp
  | succ m ih =>
    have hm : m < L + 1 := by omega
    have ihm := ih hm
    let km : Fin L := ⟨m, by omega⟩
    have hsplit :
        (∑ k : Fin L, if k.val < m + 1 then r k.succ - r k.castSucc else 0) =
        (∑ k : Fin L, if k.val < m then r k.succ - r k.castSucc else 0) +
          (r km.succ - r km.castSucc) := by
      have hterm : ∀ k : Fin L,
          (if k.val < m + 1 then r k.succ - r k.castSucc else 0) =
          (if k.val < m then r k.succ - r k.castSucc else 0) +
          (if k = km then r km.succ - r km.castSucc else 0) := by
        intro k
        by_cases hkm : k = km
        · subst hkm; simp [km]
        · have hne : k.val ≠ m := fun h => hkm (Fin.ext h)
          have hiff : (k.val < m + 1) ↔ (k.val < m) := by omega
          simp [hkm, hiff]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsplit, ← add_assoc, ihm]
    have h1 : (⟨m, hm⟩ : Fin (L + 1)) = km.castSucc := rfl
    have h2 : (⟨m + 1, hj⟩ : Fin (L + 1)) = km.succ := rfl
    rw [h1, h2]
    ring

theorem monotoneRampFun_mem_Icc {L : ℕ} {a b r : Fin (L + 1) → ℝ}
    (hr : Monotone r) (hr_range : ∀ j, r j ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    monotoneRampFun L a b r t ∈ Set.Icc (0 : ℝ) 1 := by
  change r 0 + ∑ k : Fin L, (r k.succ - r k.castSucc) * clampedRamp (b k.castSucc) (a k.succ) t ∈ _
  constructor
  · have hsum : 0 ≤ ∑ k : Fin L, (r k.succ - r k.castSucc) *
        clampedRamp (b k.castSucc) (a k.succ) t := by
      refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (clampedRamp_mem_Icc _ _ _).1
      exact sub_nonneg.mpr (hr (Fin.castSucc_le_succ k))
    linarith [(hr_range 0).1]
  · have hsum : ∑ k : Fin L, (r k.succ - r k.castSucc) *
        clampedRamp (b k.castSucc) (a k.succ) t ≤
        ∑ k : Fin L, (r k.succ - r k.castSucc) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hdiff : 0 ≤ r k.succ - r k.castSucc := sub_nonneg.mpr (hr (Fin.castSucc_le_succ k))
      calc (r k.succ - r k.castSucc) * clampedRamp (b k.castSucc) (a k.succ) t
          ≤ (r k.succ - r k.castSucc) * 1 :=
            mul_le_mul_of_nonneg_left (clampedRamp_mem_Icc _ _ _).2 hdiff
        _ = r k.succ - r k.castSucc := mul_one _
    have htel : r 0 + ∑ k : Fin L, (r k.succ - r k.castSucc) = r (Fin.last L) := by
      have h := sum_succ_sub_castSucc r (Fin.last L)
      simpa [Fin.last] using h
    linarith [(hr_range (Fin.last L)).2]

theorem monotoneRampFun_eq_on_Icc {L : ℕ} {a b r : Fin (L + 1) → ℝ}
    (hab : ∀ j, a j ≤ b j)
    (hgap : ∀ k : Fin L, b k.castSucc < a k.succ)
    (j : Fin (L + 1)) {t : ℝ} (ht : t ∈ Set.Icc (a j) (b j)) :
    monotoneRampFun L a b r t = r j := by
  have hmono_a : Monotone a := by
    intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ hle
    have hle' : m₁ ≤ m₂ := hle
    clear hle
    induction m₂ with
    | zero =>
      have : m₁ = 0 := by omega
      subst this; exact le_rfl
    | succ m ih =>
      by_cases hm : m₁ ≤ m
      · exact le_trans (ih (by omega) hm) (le_trans (hab ⟨m, by omega⟩) (le_of_lt (hgap ⟨m, by omega⟩)))
      · have : m₁ = m + 1 := by omega
        subst this; exact le_rfl
  have hmono_b : Monotone b := by
    intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ hle
    have hle' : m₁ ≤ m₂ := hle
    clear hle
    induction m₂ with
    | zero =>
      have : m₁ = 0 := by omega
      subst this; exact le_rfl
    | succ m ih =>
      by_cases hm : m₁ ≤ m
      · exact le_trans (ih (by omega) hm) (le_trans (le_of_lt (hgap ⟨m, by omega⟩)) (hab ⟨m + 1, hm₂⟩))
      · have : m₁ = m + 1 := by omega
        subst this; exact le_rfl
  change r 0 + ∑ k : Fin L, (r k.succ - r k.castSucc) * clampedRamp (b k.castSucc) (a k.succ) t = r j
  have hterm : ∀ k : Fin L,
      (r k.succ - r k.castSucc) * clampedRamp (b k.castSucc) (a k.succ) t =
      if k.val < j.val then r k.succ - r k.castSucc else 0 := by
    intro k
    split_ifs with hkj
    · have hle : k.succ ≤ j := hkj
      rw [clampedRamp_eq_one (hgap k) (le_trans (hmono_a hle) ht.1), mul_one]
    · have hle : j ≤ k.castSucc := by change j.val ≤ k.val; omega
      rw [clampedRamp_eq_zero (hgap k) (le_trans ht.2 (hmono_b hle)), mul_zero]
  simp_rw [hterm]
  exact sum_succ_sub_castSucc r j

end

end KolmogorovArnold
