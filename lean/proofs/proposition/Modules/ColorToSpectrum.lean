import ColorExponents

theorem Michel.phase_powers_inj {n q : ℕ} {θ : ℝ}
    (hq : michelTruncatedRotationPeriod n θ q)
    {x y : ℕ} (hx : x < q) (hy : y < q)
    (he : Michel.phase (Michel.rotation θ) ^ x = Michel.phase (Michel.rotation θ) ^ y) :
    x = y := by
  let ω := Michel.phase (Michel.rotation θ)
  have hω : ω ≠ 0 := Michel.phase_ne_zero (Michel.rotation_ne_zero θ)
  have hgap (m l : ℕ) (hml : m < l) (hl : l < q) (heq : ω ^ m = ω ^ l) : False := by
    have hp : ω ^ l = ω ^ (l - m) * ω ^ m := by rw [← pow_add, Nat.sub_add_cancel hml.le]
    have hd : ω ^ (l - m) = 1 := mul_right_cancel₀ (pow_ne_zero m hω) (by rw [← hp, one_mul, heq])
    exact hq.2.2.2 (l - m) (by omega) (by omega)
      ((Michel.phase_rotation_pow_eq_one_iff θ (l - m)).mp hd)
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim (hgap x y h hy he)
  · exact h
  · exact False.elim (hgap y x h hx he.symm)

theorem Michel.color_to_spectrum {n q : ℕ} {θ : ℝ} {E : Finset (Fin n × Fin n)}
    (hθ₀ : 0 < θ) (hθπ : θ < Real.pi) (hperiod : michelTruncatedRotationPeriod n θ q)
    (hcolor : michelAdmitsSpectralColoring E q) :
    θ ∈ michelAttainableSpectralAngles E := by
  classical
  obtain ⟨color, hsome, hc⟩ := hcolor
  obtain ⟨f, hbounded, hfinj, hsuccessor⟩ := Michel.color_exponents hperiod color
  let μ := Michel.rotation θ
  have hμ : μ ≠ 0 := Michel.rotation_ne_zero θ
  obtain ⟨anchors, hanz, hasep⟩ := Michel.exists_separated_anchors (ι := Fin n) μ hμ q
  let value (a : Fin n) (k : Fin q) := μ ^ f a k * anchors a
  have hvnz (a : Fin n) (k : Fin q) : value a k ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hμ) (hanz a)
  let z (v : Fin n) := match color v with
    | none => 0
    | some (a,k) => value a k
  have hz_some (v : Fin n) (a : Fin n) (k : Fin q) (h : color v = some (a,k)) : z v = value a k := by
    simp [z, h]
  have hznz : z ≠ 0 := by
    obtain ⟨v, ⟨a,k⟩, hv⟩ := hsome
    intro h
    exact hvnz a k ((hz_some v a k hv).symm.trans (congrFun h v))
  have hrow (v : Fin n) (hv : z v ≠ 0) :
      (∃ (u : Fin n) (r : ℝ), (u,v) ∈ E ∧ μ * z v = (r : ℂ) * z u) ∨
      (∃ u w, (u,v) ∈ E ∧ (w,v) ∈ E ∧ Michel.directionDet (z u) (z w) ≠ 0) := by
    cases he : color v with
    | none => exact False.elim (hv (by simp [z, he]))
    | some c =>
      obtain ⟨a,k⟩ := c
      rcases hc v a k he with ⟨u,j,hu,huColor,hei⟩ | ⟨u,w,c₁,c₂,hu,hw,huColor,hwColor,hne⟩
      · left
        have hp : Michel.phase (μ * value a k) = Michel.phase (value a j) := by
          simp only [value, Michel.phase_mul, Michel.phase_pow]
          rw [hsuccessor a k j ⟨v,he⟩ ⟨u,huColor⟩ hei, mul_assoc]
        have hd := (Michel.phase_eq_iff_det (mul_ne_zero hμ (hvnz a k)) (hvnz a j)).mp hp
        obtain ⟨r,hr⟩ := Michel.real_collinear_of_det_zero (hvnz a j) hd
        refine ⟨u,r,hu,?_⟩
        rwa [hz_some v a k he, hz_some u a j huColor]
      · right
        obtain ⟨a₁,k₁⟩ := c₁
        obtain ⟨a₂,k₂⟩ := c₂
        refine ⟨u,w,hu,hw,?_⟩
        rw [hz_some u a₁ k₁ huColor, hz_some w a₂ k₂ hwColor]
        intro hd
        have hp := (Michel.phase_eq_iff_det (hvnz a₁ k₁) (hvnz a₂ k₂)).mpr hd
        by_cases ha : a₁ = a₂
        · subst a₂
          simp only [value, Michel.phase_mul, Michel.phase_pow] at hp
          have hf := Michel.phase_powers_inj hperiod
            (hbounded a₁ k₁ ⟨u,huColor⟩) (hbounded a₁ k₂ ⟨w,hwColor⟩)
            (mul_right_cancel₀ (Michel.phase_ne_zero (hanz a₁)) hp)
          exact hne (congrArg (Prod.mk a₁) (hfinj a₁ hf))
        · exact hasep a₁ a₂ ha _ _ (hbounded a₁ k₁ ⟨u,huColor⟩)
            (hbounded a₂ k₂ ⟨w,hwColor⟩) hp
  exact ⟨hθ₀, hθπ, Michel.spectrum_of_row_directions _ z hznz μ hrow⟩
