import Mathlib

/-- The arcs are ordered source first and destination second. -/
def michelAttainableSpectralAngles {n : ℕ} (E : Finset (Fin n × Fin n)) : Set ℝ :=
  {θ | 0 < θ ∧ θ < Real.pi ∧
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ u v, (u, v) ∉ E → A v u = 0) ∧
        Complex.exp ((θ : ℂ) * Complex.I) ∈
          spectrum ℂ (A.map (fun x => (x : ℂ)))}

/-- Each colored vertex receives a successor color or two distinct colors along incoming arcs. -/
def michelAdmitsSpectralColoring {n : ℕ} (E : Finset (Fin n × Fin n)) (q : ℕ) : Prop :=
  ∃ color : Fin n → Option (Fin n × Fin q),
    (∃ v c, color v = some c) ∧
      ∀ (v a : Fin n) (k : Fin q), color v = some (a, k) →
        (∃ (u : Fin n) (j : Fin q),
          (u, v) ∈ E ∧ color u = some (a, j) ∧ j.val = (k.val + 1) % q) ∨
        (∃ (u w : Fin n) (c₁ c₂ : Fin n × Fin q),
          (u, v) ∈ E ∧ (w, v) ∈ E ∧
            color u = some c₁ ∧ color w = some c₂ ∧ c₁ ≠ c₂)

/-- The least positive rotation period up to n, with n + 1 for all other angles. -/
def michelTruncatedRotationPeriod (n : ℕ) (θ : ℝ) (q : ℕ) : Prop :=
  0 < q ∧ q ≤ n + 1 ∧
    (q = n + 1 ∨ Real.sin ((q : ℝ) * θ) = 0) ∧
    ∀ d : ℕ, 0 < d → d < q → Real.sin ((d : ℝ) * θ) ≠ 0

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n → ∀ E : Finset (Fin n × Fin n),
    michelAttainableSpectralAngles E =
      {θ : ℝ | 0 < θ ∧ θ < Real.pi ∧
        ∃ q : ℕ, michelTruncatedRotationPeriod n θ q ∧ michelAdmitsSpectralColoring E q}
