import RotationDirections

open ComplexConjugate

noncomputable def Michel.phase (z : ℂ) : ℂ := z / conj z

theorem Michel.phase_ne_zero {z : ℂ} (h : z ≠ 0) : Michel.phase z ≠ 0 :=
  div_ne_zero h ((map_ne_zero (starRingEnd ℂ)).2 h)

theorem Michel.phase_mul (z w : ℂ) :
    Michel.phase (z * w) = Michel.phase z * Michel.phase w := by
  unfold Michel.phase
  rw [map_mul, mul_div_mul_comm]

theorem Michel.phase_eq_iff_det {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    Michel.phase z = Michel.phase w ↔ Michel.directionDet z w = 0 := by
  unfold Michel.phase
  rw [div_eq_div_iff ((map_ne_zero (starRingEnd ℂ)).2 hz) ((map_ne_zero (starRingEnd ℂ)).2 hw)]
  constructor
  · intro h
    have hi := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.conj_im, Complex.conj_re] at hi
    unfold Michel.directionDet
    linarith
  · intro h
    unfold Michel.directionDet at h
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_im, Complex.conj_re]
      ring
    · simp only [Complex.mul_im, Complex.conj_im, Complex.conj_re]
      linarith

theorem Michel.phase_pow (z : ℂ) (k : ℕ) :
    Michel.phase (z ^ k) = Michel.phase z ^ k := by
  unfold Michel.phase
  rw [map_pow, div_pow]

theorem Michel.phase_one : Michel.phase 1 = 1 := by simp [Michel.phase]

theorem Michel.phase_rotation_pow_eq_one_iff (θ : ℝ) (k : ℕ) :
    Michel.phase (Michel.rotation θ) ^ k = 1 ↔ Real.sin ((k : ℝ) * θ) = 0 := by
  rw [← Michel.phase_pow, ← Michel.phase_one,
    Michel.phase_eq_iff_det (pow_ne_zero _ (Michel.rotation_ne_zero θ)) one_ne_zero]
  have hd := Michel.det_rotation_pow_eq_zero_iff θ k (z := 1) one_ne_zero
  rw [mul_one] at hd
  have he : Michel.directionDet (Michel.rotation θ ^ k) 1 =
      -Michel.directionDet 1 (Michel.rotation θ ^ k) := by
    unfold Michel.directionDet
    ring
  rw [he, neg_eq_zero]
  exact hd
