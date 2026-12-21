import SpectralBridge

open scoped BigOperators

def Michel.directionDet (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

theorem Michel.real_span_of_det_ne_zero (u v x : ℂ) (h : Michel.directionDet u v ≠ 0) :
    ∃ a b : ℝ, (a : ℂ) * u + (b : ℂ) * v = x := by
  let D := Michel.directionDet u v
  let a := (x.re * v.im - x.im * v.re) / D
  let b := (u.re * x.im - u.im * x.re) / D
  refine ⟨a, b, Complex.ext ?_ ?_⟩
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hd : D ≠ 0 := h
    dsimp [a, b]
    field_simp
    unfold D Michel.directionDet
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    have hd : D ≠ 0 := h
    dsimp [a, b]
    field_simp
    unfold D Michel.directionDet
    ring

theorem Michel.sum_single_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℂ) (u : ι) (a : ℝ) :
    (∑ j, (((Pi.single u a : ι → ℝ) j) : ℂ) * z j) = (a : ℂ) * z u := by
  rw [Finset.sum_eq_single u]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem Michel.spectrum_of_row_directions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ι → Prop) (z : ι → ℂ) (hnz : z ≠ 0) (μ : ℂ)
    (h : ∀ v, z v ≠ 0 →
      (∃ (u : ι) (a : ℝ), E u v ∧ μ * z v = (a : ℂ) * z u) ∨
      (∃ u w, E u v ∧ E w v ∧ Michel.directionDet (z u) (z w) ≠ 0)) :
    ∃ A : Matrix ι ι ℝ, (∀ i j, ¬ E i j → A j i = 0) ∧
      μ ∈ spectrum ℂ (A.map (fun x => (x : ℂ))) := by
  apply Michel.exists_matrix_of_row_combinations E z hnz μ
  intro v
  by_cases hz : z v = 0
  · exact ⟨0, by simp, by simp [hz]⟩
  rcases h v hz with ⟨u, a, hu, he⟩ | ⟨u, w, hu, hw, hd⟩
  · refine ⟨Pi.single u a, ?_, (Michel.sum_single_row z u a).trans he.symm⟩
    intro j hj
    have hju : j ≠ u := fun he => hj (he.symm ▸ hu)
    simp [Pi.single_eq_of_ne hju]
  · obtain ⟨a, b, he⟩ := Michel.real_span_of_det_ne_zero (z u) (z w) (μ * z v) hd
    refine ⟨Pi.single u a + Pi.single w b, ?_, ?_⟩
    · intro j hj
      have hju : j ≠ u := fun he => hj (he.symm ▸ hu)
      have hjw : j ≠ w := fun he => hj (he.symm ▸ hw)
      simp [Pi.single_eq_of_ne hju, Pi.single_eq_of_ne hjw]
    · simp only [Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib,
        Michel.sum_single_row]
      exact he

theorem Michel.real_collinear_of_det_zero {u v : ℂ} (hv : v ≠ 0)
    (hd : Michel.directionDet u v = 0) :
    ∃ a : ℝ, u = (a : ℂ) * v := by
  unfold Michel.directionDet at hd
  by_cases hr : v.re = 0
  · have hi : v.im ≠ 0 := fun hi => hv (Complex.ext (by simpa using hr) (by simpa using hi))
    have hur : u.re = 0 := by
      rw [hr, mul_zero, sub_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_right hi
    refine ⟨u.im / v.im, Complex.ext ?_ ?_⟩
    · simp [Complex.mul_re, hr, hur]
    · simp [Complex.mul_im, hi]
  · refine ⟨u.re / v.re, Complex.ext ?_ ?_⟩
    · simp [Complex.mul_re, hr]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [div_mul_eq_mul_div, eq_div_iff hr]
      linarith

theorem Michel.row_directions_of_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ι → Prop) (A : Matrix ι ι ℝ) (hA : ∀ i j, ¬ E i j → A j i = 0)
    {μ : ℂ} (hμ : μ ≠ 0) (hs : μ ∈ spectrum ℂ (A.map (fun x => (x : ℂ)))) :
    ∃ z : ι → ℂ, z ≠ 0 ∧ ∀ v, z v ≠ 0 →
      (∃ (u : ι) (a : ℝ), E u v ∧ z u ≠ 0 ∧ μ * z v = (a : ℂ) * z u) ∨
      (∃ u w, E u v ∧ E w v ∧ Michel.directionDet (z u) (z w) ≠ 0) := by
  classical
  obtain ⟨z, hnz, heig⟩ := (Michel.spectrum_iff_mulVec _ _).mp hs
  have hrows := (Michel.real_mulVec_eq_iff A z μ).1 heig
  refine ⟨z, hnz, fun v hv => ?_⟩
  by_cases hx : ∃ u w, E u v ∧ E w v ∧ Michel.directionDet (z u) (z w) ≠ 0
  · exact Or.inr hx
  have hex : ∃ u, E u v ∧ z u ≠ 0 := by
    by_contra hn
    have hz : (∑ i, (A v i : ℂ) * z i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : E i v
      · have hzi : z i = 0 := by
          by_contra hne
          exact hn ⟨i, hi, hne⟩
        simp [hzi]
      · simp [hA i v hi]
    exact (mul_ne_zero hμ hv) ((hrows v).symm.trans hz)
  obtain ⟨u, hu, hzu⟩ := hex
  have hcoeff (i : ι) : ∃ a : ℝ, (A v i : ℂ) * z i = (a : ℂ) * z u := by
    by_cases hi : E i v
    · have hd : Michel.directionDet (z i) (z u) = 0 := by
        by_contra hne
        exact hx ⟨i, u, hi, hu, hne⟩
      obtain ⟨r, hr⟩ := Michel.real_collinear_of_det_zero hzu hd
      refine ⟨A v i * r, ?_⟩
      rw [hr, Complex.ofReal_mul, mul_assoc]
    · exact ⟨0, by simp [hA i v hi]⟩
  choose coeff hc using hcoeff
  refine Or.inl ⟨u, ∑ i, coeff i, hu, hzu, ?_⟩
  rw [← hrows v]
  simp_rw [hc]
  push_cast
  rw [Finset.sum_mul]
