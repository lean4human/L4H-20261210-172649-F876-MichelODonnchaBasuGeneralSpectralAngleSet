import Mathlib

open scoped BigOperators Matrix

theorem Michel.spectrum_iff_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ A ↔ ∃ z : ι → ℂ, z ≠ 0 ∧ A.mulVec z = μ • z := by
  rw [← Matrix.spectrum_toLin' A, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := h.exists_hasEigenvector
    exact ⟨z, hz.2, hz.apply_eq_smul⟩
  · rintro ⟨z, hnz, hz⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (show Module.End.HasEigenvector A.toLin' μ z from
        ⟨Module.End.mem_eigenspace_iff.mpr hz, hnz⟩)

theorem Michel.real_mulVec_eq_iff {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (z : ι → ℂ) (μ : ℂ) :
    (A.map (fun x => (x : ℂ))).mulVec z = μ • z ↔
      ∀ j, (∑ i, (A j i : ℂ) * z i) = μ * z j := by
  constructor
  · intro h j
    simpa [Matrix.mulVec, dotProduct] using congrFun h j
  · intro h
    funext j
    simpa [Matrix.mulVec, dotProduct] using h j

theorem Michel.exists_matrix_of_row_combinations {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ι → Prop) (z : ι → ℂ) (hnz : z ≠ 0) (μ : ℂ)
    (h : ∀ j, ∃ row : ι → ℝ, (∀ i, ¬ E i j → row i = 0) ∧
      (∑ i, (row i : ℂ) * z i) = μ * z j) :
    ∃ A : Matrix ι ι ℝ, (∀ i j, ¬ E i j → A j i = 0) ∧
      μ ∈ spectrum ℂ (A.map (fun x => (x : ℂ))) := by
  classical
  choose row hsupport heq using h
  refine ⟨Matrix.of row, fun i j hi => hsupport j i hi, ?_⟩
  exact (Michel.spectrum_iff_mulVec _ _).mpr
    ⟨z, hnz, (Michel.real_mulVec_eq_iff _ _ _).mpr heq⟩
