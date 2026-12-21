import PhaseCycleLabel

open Finset

theorem Michel.exists_truncated_period (n : ℕ) (θ : ℝ) : ∃ q, michelTruncatedRotationPeriod n θ q := by
  classical
  by_cases h : ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ Real.sin ((k : ℝ) * θ) = 0
  · let q := Nat.find h
    have hq := Nat.find_spec h
    refine ⟨q, hq.1, by omega, Or.inr hq.2.2, ?_⟩
    intro d hd hdq hs
    exact Nat.find_min h hdq ⟨hd, by omega, hs⟩
  · exact ⟨n + 1, by omega, le_rfl, Or.inl rfl, fun d hd hdq hs => h ⟨d, hd, by omega, hs⟩⟩

theorem Michel.spectrum_to_color {n q : ℕ} {θ : ℝ} {E : Finset (Fin n × Fin n)}
    (hq : michelTruncatedRotationPeriod n θ q) (hs : θ ∈ michelAttainableSpectralAngles E) :
    michelAdmitsSpectralColoring E q := by
  classical
  obtain ⟨_, _, A, hA, hs⟩ := hs
  let μ := Michel.rotation θ
  have hμ : μ ≠ 0 := Michel.rotation_ne_zero θ
  obtain ⟨z, hznz, hrow⟩ := Michel.row_directions_of_spectrum
    (fun i j => (i,j) ∈ E) A hA hμ hs
  let P := (Finset.univ.filter fun v => z v ≠ 0).image fun v => Michel.phase (z v)
  have hP : P.card ≤ n := (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans_eq (by simp)
  have hnz : ∀ y ∈ P, y ≠ 0 := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact Michel.phase_ne_zero (Finset.mem_filter.mp hv).2
  obtain ⟨label, hlabel, hsucc⟩ := Michel.phase_set_labeled hq P hP hnz
  have phase_mem (v : Fin n) (hv : z v ≠ 0) : Michel.phase (z v) ∈ P :=
    Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩
  let phaseAt (v : Fin n) (hv : z v ≠ 0) : P := ⟨Michel.phase (z v), phase_mem v hv⟩
  let color (v : Fin n) : Option (Fin n × Fin q) :=
    if hv : z v ≠ 0 then some (label (phaseAt v hv)) else none
  have hc (v : Fin n) (hv : z v ≠ 0) : color v = some (label (phaseAt v hv)) := by
    simp [color, hv]
  refine ⟨color, ?_, ?_⟩
  · have he : ∃ v, z v ≠ 0 := by
      by_contra h
      apply hznz
      funext v
      by_contra hv
      exact h ⟨v,hv⟩
    obtain ⟨v,hv⟩ := he
    exact ⟨v,_,hc v hv⟩
  · intro v a k hvColor
    have hv : z v ≠ 0 := by
      by_contra hn
      simp [color, hn] at hvColor
    have he := Option.some.inj ((hc v hv).symm.trans hvColor)
    rcases hrow v hv with ⟨u, r, hu, huz, hr⟩ | ⟨u, w, hu, hw, hd⟩
    · left
      have hd := Michel.det_collinear _ _ r hr
      have hp := (Michel.phase_eq_iff_det (mul_ne_zero hμ hv) huz).mpr hd
      rw [Michel.phase_mul] at hp
      have hh := hsucc (phaseAt v hv) (phaseAt u huz) hp.symm
      rw [he] at hh
      refine ⟨u, (label (phaseAt u huz)).2, hu, ?_, hh.2⟩
      have huColor := hc u huz
      have hfirst : (label (phaseAt u huz)).1 = a := hh.1
      rw [← hfirst]
      exact huColor
    · right
      have hzu : z u ≠ 0 := fun h => hd (by simp [h, Michel.directionDet])
      have hzw : z w ≠ 0 := fun h => hd (by simp [h, Michel.directionDet])
      refine ⟨u,w,_,_,hu,hw,hc u hzu,hc w hzw,?_⟩
      intro h
      exact hd ((Michel.phase_eq_iff_det hzu hzw).mp (congrArg Subtype.val (hlabel h)))
