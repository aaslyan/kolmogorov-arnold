module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Instances.Rat

/-!
# Baire Space of Monotone Continuous Functions on `[0, 1]`

This file defines the complete metric space `MonoUnit` of continuous monotone functions
`[0, 1] → [0, 1]` and its `(2n + 1)`-fold product `PhiSpace n`. Since `PhiSpace n` is a complete
metric space, it is a `BaireSpace`. We also prove that strict monotonicity on `[0, 1]` is cut out
by a countable intersection of open dense subsets of `PhiSpace n`.
-/

@[expose] public section

namespace KolmogorovArnold

/-- The compact unit interval `[0, 1] ⊆ ℝ`. -/
abbrev UnitI : Type := Set.Icc (0 : ℝ) 1

/-- The closed subspace of `C(UnitI, ℝ)` consisting of monotone functions taking values in
`[0, 1]`. -/
abbrev MonoUnit : Type :=
  { φ : C(UnitI, ℝ) // Monotone φ ∧ ∀ x : UnitI, φ x ∈ Set.Icc (0 : ℝ) 1 }

/-- The Baire space of `(2n + 1)`-tuples of continuous monotone functions `[0, 1] → [0, 1]`. -/
abbrev PhiSpace (n : ℕ) : Type := Fin (2 * n + 1) → MonoUnit

theorem isClosed_monoUnit :
    IsClosed { φ : C(UnitI, ℝ) | Monotone φ ∧ ∀ x : UnitI, φ x ∈ Set.Icc (0 : ℝ) 1 } := by
  have h1 : IsClosed { φ : C(UnitI, ℝ) | Monotone φ } := by
    have heq : { φ : C(UnitI, ℝ) | Monotone φ } =
        ⋂ (x : UnitI) (y : UnitI) (_ : x ≤ y), { φ : C(UnitI, ℝ) | φ x ≤ φ y } := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rfl
    rw [heq]
    refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ => ?_
    exact isClosed_le (continuous_eval_const x) (continuous_eval_const y)
  have h2 : IsClosed { φ : C(UnitI, ℝ) | ∀ x : UnitI, φ x ∈ Set.Icc (0 : ℝ) 1 } := by
    have heq : { φ : C(UnitI, ℝ) | ∀ x : UnitI, φ x ∈ Set.Icc (0 : ℝ) 1 } =
        ⋂ x : UnitI, { φ : C(UnitI, ℝ) | 0 ≤ φ x } ∩ { φ : C(UnitI, ℝ) | φ x ≤ 1 } := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_Icc]
    rw [heq]
    refine isClosed_iInter fun x => IsClosed.inter ?_ ?_
    · exact isClosed_le continuous_const (continuous_eval_const x)
    · exact isClosed_le (continuous_eval_const x) continuous_const
  exact h1.inter h2

instance : CompleteSpace MonoUnit :=
  isClosed_monoUnit.completeSpace_coe

instance (n : ℕ) : CompleteSpace (PhiSpace n) :=
  inferInstance

instance (n : ℕ) : BaireSpace (PhiSpace n) :=
  BaireSpace.of_completelyPseudoMetrizable

/-- Convex perturbation `(1 - δ) * φ + δ * id` of `φ : MonoUnit`, which is strictly increasing
for `δ ∈ (0, 1]` and within sup-distance `δ` of `φ`. -/
def perturbStrictMono (φ : MonoUnit) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : MonoUnit :=
  ⟨⟨fun x : UnitI => (1 - δ) * φ.1 x + δ * (x : ℝ),
      by fun_prop⟩,
   ⟨fun x y hxy => by
      dsimp
      have h1 : (1 - δ) * φ.1 x ≤ (1 - δ) * φ.1 y :=
        mul_le_mul_of_nonneg_left (φ.2.1 hxy) (by linarith)
      have h2 : δ * (x : ℝ) ≤ δ * (y : ℝ) :=
        mul_le_mul_of_nonneg_left hxy (le_of_lt hδ0)
      linarith,
    fun x => by
      dsimp
      have hφ := φ.2.2 x
      have hx := x.2
      constructor <;> nlinarith [hφ.1, hφ.2, hx.1, hx.2]⟩⟩

theorem perturbStrictMono_strictMono (φ : MonoUnit) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    StrictMono (perturbStrictMono φ hδ0 hδ1).1 := by
  intro x y hxy
  have h1 : (1 - δ) * φ.1 x ≤ (1 - δ) * φ.1 y :=
    mul_le_mul_of_nonneg_left (φ.2.1 (le_of_lt hxy)) (by linarith)
  have h2 : δ * (x : ℝ) < δ * (y : ℝ) :=
    mul_lt_mul_of_pos_left hxy hδ0
  dsimp [perturbStrictMono]
  linarith

theorem dist_perturbStrictMono_le (φ : MonoUnit) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    dist (perturbStrictMono φ hδ0 hδ1) φ ≤ δ := by
  change dist (perturbStrictMono φ hδ0 hδ1).1 φ.1 ≤ δ
  rw [ContinuousMap.dist_le (le_of_lt hδ0)]
  intro x
  rw [Real.dist_eq]
  dsimp [perturbStrictMono]
  have hφ := φ.2.2 x
  have hx := x.2
  have heq : (1 - δ) * φ.1 x + δ * (x : ℝ) - φ.1 x = δ * ((x : ℝ) - φ.1 x) := by ring
  rw [heq, abs_mul, abs_of_pos hδ0]
  have habs : |(x : ℝ) - φ.1 x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hφ.1, hφ.2, hx.1, hx.2]
  nlinarith

/-- Open subset of `PhiSpace n` where every coordinate function strictly increases from `a` to `b`. -/
def strictMonoOpenSet (n : ℕ) (a b : UnitI) : Set (PhiSpace n) :=
  { Φ | ∀ q : Fin (2 * n + 1), (Φ q).1 a < (Φ q).1 b }

theorem isOpen_strictMonoOpenSet (n : ℕ) (a b : UnitI) :
    IsOpen (strictMonoOpenSet n a b) := by
  have heq : strictMonoOpenSet n a b =
      ⋂ q : Fin (2 * n + 1), { Φ : PhiSpace n | (Φ q).1 a < (Φ q).1 b } := by
    ext Φ; simp [strictMonoOpenSet]
  rw [heq]
  refine isOpen_iInter_of_finite fun q => ?_
  have hcA : Continuous fun Φ : PhiSpace n => (Φ q).1 a :=
    (continuous_eval_const a).comp (continuous_subtype_val.comp (continuous_apply q))
  have hcB : Continuous fun Φ : PhiSpace n => (Φ q).1 b :=
    (continuous_eval_const b).comp (continuous_subtype_val.comp (continuous_apply q))
  exact isOpen_lt hcA hcB

theorem dense_strictMonoOpenSet (n : ℕ) {a b : UnitI} (hab : a < b) :
    Dense (strictMonoOpenSet n a b) := by
  rw [Metric.dense_iff]
  intro Φ ε hε
  let δ : ℝ := min (ε / 2) 1
  have hδ0 : 0 < δ := lt_min (half_pos hε) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  let Φ' : PhiSpace n := fun q => perturbStrictMono (Φ q) hδ0 hδ1
  refine ⟨Φ', ?_, ?_⟩
  · change dist Φ' Φ < ε
    rw [dist_pi_lt_iff hε]
    intro q
    exact lt_of_le_of_lt (dist_perturbStrictMono_le (Φ q) hδ0 hδ1)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
  · intro q
    exact perturbStrictMono_strictMono (Φ q) hδ0 hδ1 hab

/-- A monotone function on `[0, 1]` that strictly increases on every pair of rationals in `[0, 1]`
is strictly monotone on all of `[0, 1]`. -/
theorem strictMono_of_rat_lt (φ : MonoUnit)
    (hrat : ∀ (p q : ℚ) (hp : (p : ℝ) ∈ Set.Icc (0 : ℝ) 1) (hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1),
      p < q → φ.1 ⟨p, hp⟩ < φ.1 ⟨q, hq⟩) : StrictMono φ.1 := by
  intro x y hxy
  have hx : (x : ℝ) < (y : ℝ) := hxy
  obtain ⟨p, hxp, hpy⟩ := exists_rat_btwn hx
  obtain ⟨q, hpq, hqy⟩ := exists_rat_btwn hpy
  have hp_mem : (p : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans x.2.1 (le_of_lt hxp), le_trans (le_of_lt hpy) y.2.2⟩
  have hq_mem : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans x.2.1 (le_of_lt (lt_trans hxp hpq)), le_trans (le_of_lt hqy) y.2.2⟩
  have hpq_rat : p < q := by exact_mod_cast hpq
  have h1 : φ.1 x ≤ φ.1 ⟨p, hp_mem⟩ := φ.2.1 (le_of_lt hxp)
  have h2 : φ.1 ⟨p, hp_mem⟩ < φ.1 ⟨q, hq_mem⟩ := hrat p q hp_mem hq_mem hpq_rat
  have h3 : φ.1 ⟨q, hq_mem⟩ ≤ φ.1 y := φ.2.1 (le_of_lt hqy)
  linarith

end KolmogorovArnold
