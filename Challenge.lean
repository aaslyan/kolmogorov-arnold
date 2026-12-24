module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Instances.Rat

public section

/-!
# The Kolmogorov–Arnold representation theorem: advertised statements

Every statement below uses only standard Mathlib notions: real numbers, closed intervals
`Set.Icc`, bundled continuous maps `C(X, ℝ)`, `StrictMono`, `Continuous`, `ContinuousOn`,
`Set.pi`, and finite sums over `Fin`. No definitions from the proof development appear.

* `lorentz` — the strong Lorentz form on the unit cube `[0, 1]^n` (`n ≥ 1`): universal
  positive weights `λ_p` summing to `1` and `2n + 1` universal strictly increasing continuous
  inner functions `φ_q : [0, 1] → [0, 1]`, such that every continuous `f` on `[0, 1]^n` is
  `f(x) = ∑_q g(∑_p λ_p φ_q(x_p))` for a **single** continuous outer function `g`.
* `unit_cube` — the same, for functions on `ℝ^n` continuous on `[0, 1]^n`, with inner
  functions and the outer function continuous on all of `ℝ`.
* `classical` — Kolmogorov's 1957 form, for every `n : ℕ` (including `n = 0`): universal
  continuous strictly increasing inner functions `ψ_{q,p}` and, for each `f`, continuous outer
  functions `Φ_q` with `f(x) = ∑_q Φ_q(∑_p ψ_{q,p}(x_p))`.
* `box` — the Lorentz form on an arbitrary nondegenerate compact box `∏_p [a_p, b_p]`.

In all four, the inner functions (and weights) are universal: they are chosen before `f`,
and only the outer function(s) depend on `f`.
-/

namespace KolmogorovArnoldRepresentation

/-- **Kolmogorov–Arnold representation theorem, Lorentz's single-outer-function form, on
`[0, 1]^n`.** For every `n ≥ 1` there are weights `lam p > 0` with `∑ p, lam p = 1` and
`2n + 1` strictly increasing continuous maps `φ q : [0, 1] → ℝ` with values in `[0, 1]`, such
that every continuous `f : [0, 1]^n → ℝ` equals `x ↦ ∑ q, g (∑ p, lam p * φ q (x p))` for one
continuous `g : ℝ → ℝ`. -/
theorem lorentz (n : ℕ) (hn : 1 ≤ n) :
    ∃ (lam : Fin n → ℝ) (φ : Fin (2 * n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)),
      (∀ p, 0 < lam p) ∧ (∑ p, lam p = 1) ∧
      (∀ q, StrictMono (φ q)) ∧ (∀ q x, φ q x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ f : C(Fin n → Set.Icc (0 : ℝ) 1, ℝ),
        ∃ g : C(ℝ, ℝ),
          ∀ x : Fin n → Set.Icc (0 : ℝ) 1,
            f x = ∑ q : Fin (2 * n + 1), g (∑ p : Fin n, lam p * φ q (x p)) := by
  sorry

/-- **Lorentz form for functions on `ℝ^n` continuous on the unit cube.** For every `n ≥ 1`
there are weights `lam p > 0` summing to `1` and `2n + 1` continuous strictly increasing
`φ q : ℝ → ℝ`, such that every `f : ℝ^n → ℝ` continuous on `[0, 1]^n` agrees on `[0, 1]^n`
with `x ↦ ∑ q, g (∑ p, lam p * φ q (x p))` for one continuous `g : ℝ → ℝ`. -/
theorem unit_cube (n : ℕ) (hn : 1 ≤ n) :
    ∃ (lam : Fin n → ℝ) (φ : Fin (2 * n + 1) → ℝ → ℝ),
      (∀ p, 0 < lam p) ∧ (∑ p, lam p = 1) ∧
      (∀ q, Continuous (φ q)) ∧ (∀ q, StrictMono (φ q)) ∧
      ∀ f : (Fin n → ℝ) → ℝ,
        ContinuousOn f (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) →
        ∃ g : ℝ → ℝ, Continuous g ∧
          ∀ x : Fin n → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
            f x = ∑ q : Fin (2 * n + 1), g (∑ p : Fin n, lam p * φ q (x p)) := by
  sorry

/-- **Classical Kolmogorov superposition theorem (1957), for every `n`.** There are
continuous strictly increasing `ψ q p : ℝ → ℝ` (`q < 2n + 1`, `p < n`) such that every
`f : ℝ^n → ℝ` continuous on `[0, 1]^n` agrees on `[0, 1]^n` with
`x ↦ ∑ q, Φ q (∑ p, ψ q p (x p))` for some continuous `Φ q : ℝ → ℝ`. -/
theorem classical (n : ℕ) :
    ∃ ψ : Fin (2 * n + 1) → Fin n → ℝ → ℝ,
      (∀ q p, Continuous (ψ q p)) ∧ (∀ q p, StrictMono (ψ q p)) ∧
      ∀ f : (Fin n → ℝ) → ℝ,
        ContinuousOn f (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) →
        ∃ Φ : Fin (2 * n + 1) → ℝ → ℝ,
          (∀ q, Continuous (Φ q)) ∧
          ∀ x : Fin n → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
            f x = ∑ q : Fin (2 * n + 1), Φ q (∑ p : Fin n, ψ q p (x p)) := by
  sorry

/-- **Lorentz form on an arbitrary nondegenerate compact box `∏ p, [a p, b p]`** (`n ≥ 1`,
`a p < b p`). There are weights `lam p > 0` summing to `1` and continuous strictly increasing
`ψ q p : ℝ → ℝ`, such that every `f : ℝ^n → ℝ` continuous on the box agrees on the box with
`x ↦ ∑ q, g (∑ p, lam p * ψ q p (x p))` for one continuous `g : ℝ → ℝ`. -/
theorem box (n : ℕ) (hn : 1 ≤ n) (a b : Fin n → ℝ) (hab : ∀ p, a p < b p) :
    ∃ (lam : Fin n → ℝ) (ψ : Fin (2 * n + 1) → Fin n → ℝ → ℝ),
      (∀ p, 0 < lam p) ∧ (∑ p, lam p = 1) ∧
      (∀ q p, Continuous (ψ q p)) ∧ (∀ q p, StrictMono (ψ q p)) ∧
      ∀ f : (Fin n → ℝ) → ℝ,
        ContinuousOn f (Set.pi Set.univ fun p => Set.Icc (a p) (b p)) →
        ∃ g : ℝ → ℝ, Continuous g ∧
          ∀ x : Fin n → ℝ, (∀ p, x p ∈ Set.Icc (a p) (b p)) →
            f x = ∑ q : Fin (2 * n + 1), g (∑ p : Fin n, lam p * ψ q p (x p)) := by
  sorry

end KolmogorovArnoldRepresentation
