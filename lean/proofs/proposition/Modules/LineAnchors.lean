import ProjectivePhase

open Finset
open scoped BigOperators

def Michel.anchor (r : ℝ) : ℂ := ⟨1, r⟩

theorem Michel.anchor_ne_zero (r : ℝ) : Michel.anchor r ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num [Michel.anchor] at hr

theorem Michel.phase_anchor_injective : Function.Injective (fun r => Michel.phase (Michel.anchor r)) := by
  intro r s h
  have hd := (Michel.phase_eq_iff_det (Michel.anchor_ne_zero r) (Michel.anchor_ne_zero s)).mp h
  simp [Michel.directionDet, Michel.anchor] at hd
  linarith

theorem Michel.exists_separated_anchors {ι : Type*} [Fintype ι] (μ : ℂ) (hμ : μ ≠ 0) (N : ℕ) :
    ∃ a : ι → ℂ, (∀ i, a i ≠ 0) ∧
      ∀ i j, i ≠ j → ∀ k l : ℕ, k < N → l < N →
        Michel.phase (μ ^ k * a i) ≠ Michel.phase (μ ^ l * a j) := by
  classical
  let ω := Michel.phase μ
  have hω : ω ≠ 0 := Michel.phase_ne_zero hμ
  have aux (S : Finset ι) :
      ∃ a : ι → ℝ, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ k l : ℕ, k < N → l < N →
        ω ^ k * Michel.phase (Michel.anchor (a i)) ≠ ω ^ l * Michel.phase (Michel.anchor (a j)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert i S hi ih =>
      obtain ⟨a, ha⟩ := ih
      let forbidden := (S ×ˢ (Finset.range N ×ˢ Finset.range N)).image fun p =>
        (ω ^ p.2.2 * Michel.phase (Michel.anchor (a p.1))) / ω ^ p.2.1
      have hinf := Set.infinite_range_of_injective Michel.phase_anchor_injective
      obtain ⟨_, ⟨r, rfl⟩, hr⟩ := hinf.exists_notMem_finset forbidden
      have hnew (j : ι) (hj : j ∈ S) (k l : ℕ) (hk : k < N) (hl : l < N) :
          ω ^ k * Michel.phase (Michel.anchor r) ≠ ω ^ l * Michel.phase (Michel.anchor (a j)) := by
        intro he
        apply hr
        apply Finset.mem_image.mpr
        refine ⟨(j, k, l), by simp [hj, hk, hl], ?_⟩
        change ω ^ l * Michel.phase (Michel.anchor (a j)) / ω ^ k =
          Michel.phase (Michel.anchor r)
        symm
        apply (eq_div_iff (pow_ne_zero k hω)).2
        rw [mul_comm (Michel.phase (Michel.anchor r)) (ω ^ k)]
        exact he
      refine ⟨Function.update a i r, ?_⟩
      intro j hj m hm hjm k l hk hl
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j
        have hmi : m ≠ i := hjm.symm
        have hmS : m ∈ S := (Finset.mem_insert.mp hm).resolve_left hmi
        simpa [Function.update_of_ne hmi] using hnew m hmS k l hk hl
      · have hji : j ≠ i := fun he => hi (he ▸ hj)
        rcases Finset.mem_insert.mp hm with he | hm
        · subst m
          simpa [Function.update_of_ne hji] using (hnew j hj l k hl hk).symm
        · have hmi : m ≠ i := fun he => hi (he ▸ hm)
          simpa [Function.update_of_ne hji, Function.update_of_ne hmi] using ha j hj m hm hjm k l hk hl
  obtain ⟨a, ha⟩ := aux Finset.univ
  refine ⟨fun i => Michel.anchor (a i), fun i => Michel.anchor_ne_zero (a i), ?_⟩
  intro i j hij k l hk hl
  simp only [Michel.phase_mul, Michel.phase_pow]
  exact ha i (mem_univ i) j (mem_univ j) hij k l hk hl
