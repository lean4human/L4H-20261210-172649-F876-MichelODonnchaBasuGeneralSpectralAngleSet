import RowCoordinates

noncomputable def Michel.rotation (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

theorem Michel.rotation_ne_zero (θ : ℝ) : Michel.rotation θ ≠ 0 :=
  Complex.exp_ne_zero _

theorem Michel.rotation_re (θ : ℝ) : (Michel.rotation θ).re = Real.cos θ := by
  simp [Michel.rotation, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re]

theorem Michel.rotation_im (θ : ℝ) : (Michel.rotation θ).im = Real.sin θ := by
  simp [Michel.rotation, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_im]

theorem Michel.rotation_pow (θ : ℝ) (k : ℕ) :
    Michel.rotation θ ^ k = Michel.rotation ((k : ℝ) * θ) := by
  unfold Michel.rotation
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem Michel.det_rotation (θ : ℝ) (z : ℂ) :
    Michel.directionDet z (Michel.rotation θ * z) =
      Complex.normSq z * Real.sin θ := by
  unfold Michel.directionDet
  rw [Complex.mul_im, Complex.mul_re, Michel.rotation_re, Michel.rotation_im, Complex.normSq_apply]
  ring

theorem Michel.det_rotation_pow_eq_zero_iff (θ : ℝ) (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Michel.directionDet z (Michel.rotation θ ^ k * z) = 0 ↔
      Real.sin ((k : ℝ) * θ) = 0 := by
  rw [Michel.rotation_pow, Michel.det_rotation, mul_eq_zero]
  simp [hz]

theorem Michel.det_mul_same (x y c : ℂ) :
    Michel.directionDet (c * x) (c * y) = Complex.normSq c * Michel.directionDet x y := by
  unfold Michel.directionDet
  simp only [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

theorem Michel.det_collinear (x y : ℂ) (a : ℝ) (h : x = (a : ℂ) * y) :
    Michel.directionDet x y = 0 := by
  rw [h]
  unfold Michel.directionDet
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  ring
