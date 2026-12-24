module

public import KolmogorovArnold

public section

/-!
# Proved statements

Each declaration has exactly the statement of its counterpart in `Challenge.lean` and is
proved by the corresponding theorem of the development in `KolmogorovArnold/Theorem.lean`.
-/

namespace KolmogorovArnoldRepresentation

theorem lorentz (n : ℕ) (hn : 1 ≤ n) :
    ∃ (lam : Fin n → ℝ) (φ : Fin (2 * n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)),
      (∀ p, 0 < lam p) ∧ (∑ p, lam p = 1) ∧
      (∀ q, StrictMono (φ q)) ∧ (∀ q x, φ q x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ f : C(Fin n → Set.Icc (0 : ℝ) 1, ℝ),
        ∃ g : C(ℝ, ℝ),
          ∀ x : Fin n → Set.Icc (0 : ℝ) 1,
            f x = ∑ q : Fin (2 * n + 1), g (∑ p : Fin n, lam p * φ q (x p)) :=
  KolmogorovArnold.kolmogorov_arnold_lorentz n hn

theorem unit_cube (n : ℕ) (hn : 1 ≤ n) :
    ∃ (lam : Fin n → ℝ) (φ : Fin (2 * n + 1) → ℝ → ℝ),
      (∀ p, 0 < lam p) ∧ (∑ p, lam p = 1) ∧
      (∀ q, Continuous (φ q)) ∧ (∀ q, StrictMono (φ q)) ∧
      ∀ f : (Fin n → ℝ) → ℝ,
        ContinuousOn f (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) →
        ∃ g : ℝ → ℝ, Continuous g ∧
          ∀ x : Fin n → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
            f x = ∑ q : Fin (2 * n + 1), g (∑ p : Fin n, lam p * φ q (x p)) :=
  KolmogorovArnold.kolmogorov_arnold_unitCube n hn

theorem classical (n : ℕ) :
    ∃ ψ : Fin (2 * n + 1) → Fin n → ℝ → ℝ,
      (∀ q p, Continuous (ψ q p)) ∧ (∀ q p, StrictMono (ψ q p)) ∧
      ∀ f : (Fin n → ℝ) → ℝ,
        ContinuousOn f (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) →
        ∃ Φ : Fin (2 * n + 1) → ℝ → ℝ,
          (∀ q, Continuous (Φ q)) ∧
          ∀ x : Fin n → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
            f x = ∑ q : Fin (2 * n + 1), Φ q (∑ p : Fin n, ψ q p (x p)) :=
  KolmogorovArnold.kolmogorov_arnold_classical n

theorem box (n : ℕ) (hn : 1 ≤ n) (a b : Fin n → ℝ) (hab : ∀ p, a p < b p) :
    ∃ (lam : Fin n → ℝ) (ψ : Fin (2 * n + 1) → Fin n → ℝ → ℝ),
      (∀ p, 0 < lam p) ∧ (∑ p, lam p = 1) ∧
      (∀ q p, Continuous (ψ q p)) ∧ (∀ q p, StrictMono (ψ q p)) ∧
      ∀ f : (Fin n → ℝ) → ℝ,
        ContinuousOn f (Set.pi Set.univ fun p => Set.Icc (a p) (b p)) →
        ∃ g : ℝ → ℝ, Continuous g ∧
          ∀ x : Fin n → ℝ, (∀ p, x p ∈ Set.Icc (a p) (b p)) →
            f x = ∑ q : Fin (2 * n + 1), g (∑ p : Fin n, lam p * ψ q p (x p)) :=
  KolmogorovArnold.kolmogorov_arnold_box n hn a b hab

end KolmogorovArnoldRepresentation
