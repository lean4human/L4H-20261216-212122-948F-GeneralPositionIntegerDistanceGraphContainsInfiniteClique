import Mathlib

def wishpool_target_prop : Prop :=
  let Point := ℝ × ℝ
  let sqDist : Point → Point → ℝ := fun p q =>
    (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2
  let generalPosition : Set Point → Prop := fun A =>
    (∀ p q r : Point, p ∈ A → q ∈ A → r ∈ A →
      p ≠ q → p ≠ r → q ≠ r →
      (q.1 - p.1) * (r.2 - p.2) ≠ (q.2 - p.2) * (r.1 - p.1)) ∧
    (∀ p q r s : Point, p ∈ A → q ∈ A → r ∈ A → s ∈ A →
      p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
      ¬ ∃ o : Point, sqDist o p = sqDist o q ∧
        sqDist o p = sqDist o r ∧ sqDist o p = sqDist o s)
  let adjacent : Point → Point → Prop := fun p q =>
    p ≠ q ∧ ∃ n : ℕ, 0 < n ∧ sqDist p q = (n : ℝ) ^ 2
  ∃ A : Set Point, A.Infinite ∧ generalPosition A ∧
    ∃ C : Set Point, C ⊆ A ∧ C.Infinite ∧
      ∀ p ∈ C, ∀ q ∈ C, p ≠ q → adjacent p q
