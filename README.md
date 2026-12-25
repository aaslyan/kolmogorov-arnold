# Kolmogorov–Arnold Representation Theorem in Lean 4

A complete, self-contained formalization of the **Kolmogorov–Arnold representation theorem** (in its strong **Lorentz–Kahane** single-outer-function form, together with the classical Kolmogorov 1957 and arbitrary compact-box corollaries) in **Lean 4** (`v4.36.0`) and **Mathlib**.

- **Zero `sorry`s, zero `admit`s, zero custom axioms**
- **Standard Lean axioms only**: `[propext, Classical.choice, Quot.sound]`
- **Clean build**: 0 errors, 0 warnings (~1,953 lines of Lean across 6 modules)

## Main Theorems

All main results are proved in [`KolmogorovArnold/Theorem.lean`](KolmogorovArnold/Theorem.lean) and re-exported from [`KolmogorovArnold.lean`](KolmogorovArnold.lean).

### 1. Strong Lorentz–Kahane Representation on $[0, 1]^n$

```lean
theorem kolmogorov_arnold_lorentz (n : ℕ) (hn : 1 ≤ n) :
    ∃ (lam : Fin n → ℝ) (φ : Fin (2 * n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)),
      (∀ p, 0 < lam p) ∧ (∑ p, lam p = 1) ∧
      (∀ q, StrictMono (φ q)) ∧ (∀ q x, φ q x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ f : C(Fin n → Set.Icc (0 : ℝ) 1, ℝ),
        ∃ g : C(ℝ, ℝ),
          ∀ x : Fin n → Set.Icc (0 : ℝ) 1,
            f x = ∑ q : Fin (2 * n + 1), g (∑ p : Fin n, lam p * φ q (x p))
```

For every dimension $n \ge 1$, there exist universal positive weights $\lambda_1, \dots, \lambda_n > 0$ summing to $1$ and $2n + 1$ strictly increasing continuous inner functions $\varphi_0, \dots, \varphi_{2n} \colon [0, 1] \to [0, 1]$ such that **every** continuous function $f \colon [0, 1]^n \to \mathbb{R}$ is represented using a **single** continuous outer function $g \colon \mathbb{R} \to \mathbb{R}$:
$$f(x_1, \dots, x_n) = \sum_{q=0}^{2n} g\!\left(\sum_{p=1}^{n} \lambda_p \, \varphi_q(x_p)\right).$$

### 2. Global $\mathbb{R}^n$ Unit-Cube Form

```lean
theorem kolmogorov_arnold_unitCube (n : ℕ) (hn : 1 ≤ n) :
    ∃ (lam : Fin n → ℝ) (φ : Fin (2 * n + 1) → ℝ → ℝ),
      (∀ p, 0 < lam p) ∧ (∑ p, lam p = 1) ∧
      (∀ q, Continuous (φ q)) ∧ (∀ q, StrictMono (φ q)) ∧
      ∀ f : (Fin n → ℝ) → ℝ,
        ContinuousOn f (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) →
        ∃ g : ℝ → ℝ, Continuous g ∧
          ∀ x : Fin n → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
            f x = ∑ q : Fin (2 * n + 1), g (∑ p : Fin n, lam p * φ q (x p))
```

### 3. Classical Kolmogorov–Arnold Theorem (1957), All $n : \mathbb{N}$

```lean
theorem kolmogorov_arnold_classical (n : ℕ) :
    ∃ ψ : Fin (2 * n + 1) → Fin n → ℝ → ℝ,
      (∀ q p, Continuous (ψ q p)) ∧ (∀ q p, StrictMono (ψ q p)) ∧
      ∀ f : (Fin n → ℝ) → ℝ,
        ContinuousOn f (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) →
        ∃ Φ : Fin (2 * n + 1) → ℝ → ℝ,
          (∀ q, Continuous (Φ q)) ∧
          ∀ x : Fin n → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
            f x = ∑ q : Fin (2 * n + 1), Φ q (∑ p : Fin n, ψ q p (x p))
```

### 4. Arbitrary Compact Box $\prod_{p=1}^n [a_p, b_p]$

```lean
theorem kolmogorov_arnold_box (n : ℕ) (hn : 1 ≤ n) (a b : Fin n → ℝ) (hab : ∀ p, a p < b p) :
    ∃ (lam : Fin n → ℝ) (ψ : Fin (2 * n + 1) → Fin n → ℝ → ℝ),
      (∀ p, 0 < lam p) ∧ (∑ p, lam p = 1) ∧
      (∀ q p, Continuous (ψ q p)) ∧ (∀ q p, StrictMono (ψ q p)) ∧
      ∀ f : (Fin n → ℝ) → ℝ,
        ContinuousOn f (Set.pi Set.univ fun p => Set.Icc (a p) (b p)) →
        ∃ g : ℝ → ℝ, Continuous g ∧
          ∀ x : Fin n → ℝ, (∀ p, x p ∈ Set.Icc (a p) (b p)) →
            f x = ∑ q : Fin (2 * n + 1), g (∑ p : Fin n, lam p * ψ q p (x p))
```

## Proof Architecture (Kahane's Baire-Category Proof)

The proof follows J.-P. Kahane's 1975 Baire-category proof of G. G. Lorentz's single-outer-function strengthening of Kolmogorov (1957):

| Module | Lines | Contents |
|---|---:|---|
| [`KolmogorovArnold/BaireSpace.lean`](KolmogorovArnold/BaireSpace.lean) | 160 | Complete metric / Baire space `PhiSpace n = Fin (2 * n + 1) → MonoUnit` of tuples of continuous nondecreasing functions $[0,1] \to [0,1]$, plus open-dense sets forcing strict monotonicity across rational pairs. |
| [`KolmogorovArnold/Prelims.lean`](KolmogorovArnold/Prelims.lean) | 449 | Positive $\mathbb{Q}$-linearly independent weights summing to $1$ (`exists_pos_linearIndependent_sum_one`), distinct rationals in open intervals, bounded tent-function interpolation (`exists_continuous_interp`), and piecewise-linear monotone ramp functions (`monotoneRampFun`). |
| [`KolmogorovArnold/GridCovering.lean`](KolmogorovArnold/GridCovering.lean) | 251 | $2n + 1$ shifted periodic interval grids of interval width $2n\gamma$ and gap $\gamma$; pigeonhole covering lemma (`card_good_grids_ge`) proving every $x \in [0, 1]^n$ lies in a grid cube for at least $n + 1$ of the $2n + 1$ grids. |
| [`KolmogorovArnold/Density.lean`](KolmogorovArnold/Density.lean) | 678 | Kahane's open-dense approximation sets `goodOpenSet n lam f` (`isOpen_goodOpenSet` and `dense_goodOpenSet`) via cushioned strict extensions (`cushionExt`), rational plateaus with pairwise distinct rational values (which, together with the $\mathbb{Q}$-linear independence of the weights, make the cube sums pairwise distinct), and tent interpolation. |
| [`KolmogorovArnold/Theorem.lean`](KolmogorovArnold/Theorem.lean) | 408 | Baire category intersection over a countable dense subset of $C([0,1]^n, \mathbb{R})$ (`exists_universal_phi`), geometric-series iteration via `continuous_tsum` (`exists_outer_of_universal`), and all four main representation theorems. |
| [`KolmogorovArnold.lean`](KolmogorovArnold.lean) | 7 | Root module re-exporting the full library. |

## Building & Verifying

Requires [elan](https://github.com/leanprover/elan) (Lean toolchain `leanprover/lean4:v4.36.0`).

```bash
lake exe cache get
lake build
```

To audit the axioms of all four main theorems:

```bash
lake env lean --stdin <<'EOF'
import KolmogorovArnold
#print axioms KolmogorovArnold.kolmogorov_arnold_lorentz
#print axioms KolmogorovArnold.kolmogorov_arnold_unitCube
#print axioms KolmogorovArnold.kolmogorov_arnold_classical
#print axioms KolmogorovArnold.kolmogorov_arnold_box
EOF
```

Expected output:

```text
'KolmogorovArnold.kolmogorov_arnold_lorentz' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovArnold.kolmogorov_arnold_unitCube' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovArnold.kolmogorov_arnold_classical' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovArnold.kolmogorov_arnold_box' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## References

- A. N. Kolmogorov, *On the representation of continuous functions of many variables by superposition of continuous functions of one variable and addition*, Dokl. Akad. Nauk SSSR **114** (1957), 953–956.
- V. I. Arnold, *On functions of three variables*, Dokl. Akad. Nauk SSSR **114** (1957), 679–681.
- G. G. Lorentz, *Approximation of Functions*, Holt, Rinehart and Winston, 1966.
- J.-P. Kahane, *Sur le théorème de superposition de Kolmogorov*, J. Approximation Theory **13** (1975), 229–234.
