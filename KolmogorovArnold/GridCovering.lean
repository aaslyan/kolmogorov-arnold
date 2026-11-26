module

public import KolmogorovArnold.BaireSpace
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Shifted Periodic Interval Grids for Kahane's Proof

For a dimension `n : ℕ` and mesh width `γ > 0`, we define `2n + 1` shifted families of closed
intervals of length `2n * γ` separated by gaps of length `γ`:
`gridInterval n γ q k = [(k*(2n+1) + q) * γ, (k*(2n+1) + q + 2n) * γ]`.

Every real number `t` misses at most one of the `2n + 1` families, so every point `x ∈ [0, 1]^n`
belongs to a grid cube in at least `n + 1` of the `2n + 1` families.
-/

@[expose] public section

namespace KolmogorovArnold

/-- Left endpoint `(k * (2n + 1) + q) * γ` of the `(q, k)`-th grid interval. -/
def gridA (n : ℕ) (γ : ℝ) (q : Fin (2 * n + 1)) (k : ℤ) : ℝ :=
  ((k * (2 * n + 1 : ℤ) + (q.val : ℤ) : ℤ) : ℝ) * γ

/-- Right endpoint `(k * (2n + 1) + q + 2n) * γ` of the `(q, k)`-th grid interval. -/
def gridB (n : ℕ) (γ : ℝ) (q : Fin (2 * n + 1)) (k : ℤ) : ℝ :=
  ((k * (2 * n + 1 : ℤ) + (q.val : ℤ) + (2 * n : ℤ) : ℤ) : ℝ) * γ

/-- The closed grid interval `[gridA n γ q k, gridB n γ q k]`. -/
def gridInterval (n : ℕ) (γ : ℝ) (q : Fin (2 * n + 1)) (k : ℤ) : Set ℝ :=
  Set.Icc (gridA n γ q k) (gridB n γ q k)

theorem gridA_le_gridB (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (q : Fin (2 * n + 1)) (k : ℤ) :
    gridA n γ q k ≤ gridB n γ q k := by
  unfold gridA gridB
  have h1 : (k * (2 * n + 1 : ℤ) + (q.val : ℤ) : ℤ) ≤
      k * (2 * n + 1 : ℤ) + (q.val : ℤ) + (2 * n : ℤ) := by omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (le_of_lt hγ)

theorem gridB_lt_gridA_succ (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (q : Fin (2 * n + 1)) (k : ℤ) :
    gridB n γ q k < gridA n γ q (k + 1) := by
  unfold gridA gridB
  have h1 : (k * (2 * n + 1 : ℤ) + (q.val : ℤ) + (2 * n : ℤ) : ℤ) <
      (k + 1) * (2 * n + 1 : ℤ) + (q.val : ℤ) := by nlinarith
  exact mul_lt_mul_of_pos_right (by exact_mod_cast h1) hγ

theorem gridB_sub_gridA (n : ℕ) (γ : ℝ) (q : Fin (2 * n + 1)) (k : ℤ) :
    gridB n γ q k - gridA n γ q k = (2 * n : ℝ) * γ := by
  unfold gridA gridB
  push_cast
  ring

theorem gridA_succ_sub_gridB (n : ℕ) (γ : ℝ) (q : Fin (2 * n + 1)) (k : ℤ) :
    gridA n γ q (k + 1) - gridB n γ q k = γ := by
  unfold gridA gridB
  push_cast
  ring

theorem gridA_succ_sub_gridA (n : ℕ) (γ : ℝ) (q : Fin (2 * n + 1)) (k : ℤ) :
    gridA n γ q (k + 1) - gridA n γ q k = (2 * n + 1 : ℝ) * γ := by
  unfold gridA
  push_cast
  ring

/-- Every real number `t` belongs to `⋃ k : ℤ, gridInterval n γ q k` for all `q` except at most
one excluded index `badGridIndex n γ t`. -/
noncomputable def badGridIndex (n : ℕ) (γ : ℝ) (t : ℝ) : Fin (2 * n + 1) :=
  let m : ℤ := ⌊t / γ⌋
  let r : ℤ := (m + 1) % (2 * n + 1 : ℤ)
  ⟨r.toNat, by
    have hpos : (0 : ℤ) < (2 * n + 1 : ℤ) := by omega
    have h1 : 0 ≤ r := Int.emod_nonneg (m + 1) (by omega)
    have h2 : r < (2 * n + 1 : ℤ) := Int.emod_lt_of_pos (m + 1) hpos
    omega⟩

theorem mem_gridInterval_of_ne_badGridIndex (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (t : ℝ)
    {q : Fin (2 * n + 1)} (hq : q ≠ badGridIndex n γ t) :
    ∃ k : ℤ, t ∈ gridInterval n γ q k := by
  let M : ℤ := (2 * n + 1 : ℤ)
  let m : ℤ := ⌊t / γ⌋
  let k₀ : ℤ := m / M
  let r₀ : ℤ := m % M
  have hM_pos : 0 < M := by omega
  have hr0_ge : 0 ≤ r₀ := Int.emod_nonneg m (by omega)
  have hr0_lt : r₀ < M := Int.emod_lt_of_pos m hM_pos
  have hm_eq : k₀ * M + r₀ = m := by
    have := Int.mul_ediv_add_emod m M
    linarith [mul_comm k₀ M]
  have hm_le : (m : ℝ) * γ ≤ t := by
    have := Int.floor_le (t / γ)
    exact (le_div_iff₀ hγ).mp this
  have ht_lt : t < ((m + 1 : ℤ) : ℝ) * γ := by
    have := Int.lt_floor_add_one (t / γ)
    have hcast : ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact (div_lt_iff₀ hγ).mp this
  have hbad_val : (badGridIndex n γ t).val = ((m + 1) % M).toNat := rfl
  have hq_ne_mod : (q.val : ℤ) ≠ (m + 1) % M := by
    intro heq
    apply hq
    apply Fin.ext
    rw [hbad_val]
    have hnn : 0 ≤ (m + 1) % M := Int.emod_nonneg (m + 1) (by omega)
    omega
  have hM_def : M = (2 * n + 1 : ℤ) := rfl
  by_cases hle : (q.val : ℤ) ≤ r₀
  · refine ⟨k₀, ?_, ?_⟩
    · unfold gridA
      have h1 : k₀ * M + (q.val : ℤ) ≤ m := by linarith [hm_eq]
      exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (le_of_lt hγ)) hm_le
    · unfold gridB
      have hnot_last : ¬ ((q.val : ℤ) = 0 ∧ r₀ = 2 * n) := by
        rintro ⟨hq0, hr2n⟩
        apply hq_ne_mod
        have hdiv : (m + 1) = (k₀ + 1) * M := by nlinarith [hm_eq, hM_def]
        rw [hdiv, Int.mul_emod_left, hq0]
      have hdiff : r₀ + 1 ≤ (q.val : ℤ) + (2 * n : ℤ) := by omega
      have h1 : m + 1 ≤ k₀ * M + (q.val : ℤ) + (2 * n : ℤ) := by linarith [hm_eq]
      exact le_trans (le_of_lt ht_lt)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (le_of_lt hγ))
  · refine ⟨k₀ - 1, ?_, ?_⟩
    · unfold gridA
      have hq_lt : (q.val : ℤ) < M := by omega
      have h1 : (k₀ - 1) * M + (q.val : ℤ) ≤ m := by nlinarith [hm_eq, hr0_ge, hq_lt]
      exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (le_of_lt hγ)) hm_le
    · unfold gridB
      have hne_succ : (q.val : ℤ) ≠ r₀ + 1 := by
        intro hqr
        apply hq_ne_mod
        have hlt : r₀ + 1 < M := by omega
        have hmod : (m + 1) % M = r₀ + 1 := by
          have : m + 1 = M * k₀ + (r₀ + 1) := by linarith [hm_eq, mul_comm k₀ M]
          rw [this, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) hlt]
        rw [hmod, hqr]
      have hdiff : r₀ + 2 ≤ (q.val : ℤ) := by omega
      have h1 : m + 1 ≤ (k₀ - 1) * M + (q.val : ℤ) + (2 * n : ℤ) := by
        nlinarith [hm_eq, hM_def, hdiff]
      exact le_trans (le_of_lt ht_lt)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (le_of_lt hγ))

/-- For `K ≥ 1` and `γ = 1 / ((2n + 1) * K)`, any `k : ℤ` whose grid interval intersects `[0, 1]`
lies in `[-1, K]`, i.e., `k = (j : ℤ) - 1` for some `j : Fin (K + 2)`. -/
theorem grid_index_bounds (n : ℕ) {K : ℕ} (hK : 1 ≤ K) (q : Fin (2 * n + 1)) {k : ℤ} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hmem : t ∈ gridInterval n (1 / ((2 * n + 1 : ℝ) * (K : ℝ))) q k) :
    -1 ≤ k ∧ k ≤ (K : ℤ) := by
  let γ : ℝ := 1 / ((2 * n + 1 : ℝ) * (K : ℝ))
  have hγ : 0 < γ := by positivity
  have hMγ : ((2 * n + 1 : ℝ) * (K : ℝ)) * γ = 1 := by
    dsimp [γ]
    field_simp
  constructor
  · by_contra hlt
    have hk : k ≤ -2 := by omega
    have hB : gridB n γ q k < 0 := by
      unfold gridB
      have h1 : k * (2 * n + 1 : ℤ) + (q.val : ℤ) + (2 * n : ℤ) < 0 := by nlinarith [q.isLt]
      exact mul_neg_of_neg_of_pos (by exact_mod_cast h1) hγ
    linarith [ht.1, hmem.2]
  · by_contra hgt
    have hk : (K : ℤ) + 1 ≤ k := by omega
    have hA : 1 < gridA n γ q k := by
      unfold gridA
      have h1 : (K : ℤ) * (2 * n + 1 : ℤ) < k * (2 * n + 1 : ℤ) + (q.val : ℤ) := by
        nlinarith [q.isLt]
      have h1R : ((K : ℝ) * (2 * n + 1 : ℝ)) <
          ((k * (2 * n + 1 : ℤ) + (q.val : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
      have h2 := mul_lt_mul_of_pos_right h1R hγ
      linarith [hMγ]
    linarith [ht.2, hmem.1]

/-- For `K ≥ 1` and `γ = 1 / ((2n + 1) * K)`, the indexed endpoints `k ∈ [-1, K]` span beyond
`[0, 1]` and stay inside `[-1, 3]`. -/
theorem grid_endpoints_cover_unit (n : ℕ) {K : ℕ} (hK : 1 ≤ K) (q : Fin (2 * n + 1)) :
    let γ : ℝ := 1 / ((2 * n + 1 : ℝ) * (K : ℝ))
    (-1 ≤ gridA n γ q (-1) ∧ gridA n γ q (-1) ≤ 0 ∧
     1 ≤ gridB n γ q (K : ℤ) ∧ gridB n γ q (K : ℤ) ≤ 3) := by
  intro γ
  have hγ : 0 < γ := by positivity
  have hMγ : ((2 * n + 1 : ℝ) * (K : ℝ)) * γ = 1 := by
    dsimp [γ]; field_simp
  have hγ_le : (2 * n + 1 : ℝ) * γ ≤ 1 := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have h2n : (0 : ℝ) < (2 * n + 1 : ℝ) := by positivity
    nlinarith [hMγ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gridA
    have h1 : -(2 * n + 1 : ℤ) ≤ (-1 : ℤ) * (2 * n + 1 : ℤ) + (q.val : ℤ) := by omega
    have h2 : (-(2 * n + 1 : ℝ)) * γ ≤ (((-1 : ℤ) * (2 * n + 1 : ℤ) + (q.val : ℤ) : ℤ) : ℝ) * γ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (le_of_lt hγ)
    linarith
  · unfold gridA
    have h1 : (-1 : ℤ) * (2 * n + 1 : ℤ) + (q.val : ℤ) ≤ 0 := by omega
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h1) (le_of_lt hγ)
  · unfold gridB
    have hnn : (0 : ℤ) ≤ (q.val : ℤ) + (2 * n : ℤ) := by omega
    have h1 : (K : ℤ) * (2 * n + 1 : ℤ) ≤
        (K : ℤ) * (2 * n + 1 : ℤ) + (q.val : ℤ) + (2 * n : ℤ) := by linarith
    have h2 : ((K : ℝ) * (2 * n + 1 : ℝ)) * γ ≤
        (((K : ℤ) * (2 * n + 1 : ℤ) + (q.val : ℤ) + (2 * n : ℤ) : ℤ) : ℝ) * γ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (le_of_lt hγ)
    linarith [hMγ]
  · unfold gridB
    have hub : (q.val : ℤ) + (2 * n : ℤ) ≤ 2 * (2 * n + 1 : ℤ) := by omega
    have h1 : (K : ℤ) * (2 * n + 1 : ℤ) + (q.val : ℤ) + (2 * n : ℤ) ≤
        (K : ℤ) * (2 * n + 1 : ℤ) + 2 * (2 * n + 1 : ℤ) := by linarith
    have h2 : (((K : ℤ) * (2 * n + 1 : ℤ) + (q.val : ℤ) + (2 * n : ℤ) : ℤ) : ℝ) * γ ≤
        ((K : ℝ) * (2 * n + 1 : ℝ) + 2 * (2 * n + 1 : ℝ)) * γ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (le_of_lt hγ)
    linarith [hMγ, hγ_le]

/-- **Main Grid Covering Lemma**: For every `x : Fin n → UnitI`, at least `n + 1` of the `2n + 1`
indices `q` satisfy `∀ p, ∃ j : Fin (K + 2), x p ∈ gridInterval n γ q (j - 1)`. -/
theorem card_good_grids_ge (n : ℕ) {K : ℕ} (hK : 1 ≤ K) (x : Fin n → UnitI)
    [DecidablePred fun q : Fin (2 * n + 1) =>
      ∀ p : Fin n, ∃ j : Fin (K + 2),
        (x p : ℝ) ∈ gridInterval n (1 / ((2 * n + 1 : ℝ) * (K : ℝ))) q ((j.val : ℤ) - 1)] :
    n + 1 ≤ (Finset.univ.filter fun q : Fin (2 * n + 1) =>
      ∀ p : Fin n, ∃ j : Fin (K + 2),
        (x p : ℝ) ∈ gridInterval n (1 / ((2 * n + 1 : ℝ) * (K : ℝ))) q ((j.val : ℤ) - 1)).card := by
  let γ : ℝ := 1 / ((2 * n + 1 : ℝ) * (K : ℝ))
  let goodQ : Finset (Fin (2 * n + 1)) :=
    Finset.univ.filter fun q =>
      ∀ p : Fin n, ∃ j : Fin (K + 2), (x p : ℝ) ∈ gridInterval n γ q ((j.val : ℤ) - 1)
  change n + 1 ≤ goodQ.card
  have hγ : 0 < γ := by positivity
  let badQ : Finset (Fin (2 * n + 1)) :=
    Finset.univ.image fun p : Fin n => badGridIndex n γ (x p : ℝ)
  have hbad_card : badQ.card ≤ n := by
    calc badQ.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  have hcompl_sub : Finset.univ \ badQ ⊆ goodQ := by
    intro q hq
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, badQ, Finset.mem_image,
      not_exists] at hq
    simp only [goodQ, Finset.mem_filter, Finset.mem_univ, true_and]
    intro p
    have hne : q ≠ badGridIndex n γ (x p : ℝ) := fun heq => hq p heq.symm
    obtain ⟨k, hk⟩ := mem_gridInterval_of_ne_badGridIndex n hγ (x p : ℝ) hne
    obtain ⟨hk1, hk2⟩ := grid_index_bounds n hK q (x p).2 hk
    refine ⟨⟨(k + 1).toNat, by omega⟩, ?_⟩
    have hcast : (((k + 1).toNat : ℤ) - 1) = k := by omega
    change (x p : ℝ) ∈ gridInterval n γ q ((((k + 1).toNat : ℤ)) - 1)
    rwa [hcast]
  have hsdiff_card : (Finset.univ \ badQ).card = (2 * n + 1) - badQ.card := by
    rw [Finset.card_sdiff, Finset.inter_univ]
    simp
  have hle := Finset.card_le_card hcompl_sub
  omega

end KolmogorovArnold
