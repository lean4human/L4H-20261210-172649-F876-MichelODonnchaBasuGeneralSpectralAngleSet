import PhasePathLabel

open Finset

theorem Michel.pow_mod_of_pow_eq_one (ω : ℂ) (q k : ℕ) (h : ω ^ q = 1) :
    ω ^ (k % q) = ω ^ k := by
  calc
    ω ^ (k % q) = ω ^ (k % q + q * (k / q)) := by rw [pow_add, pow_mul, h, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem Michel.phase_cycles_labeled {n q : ℕ} {θ : ℝ}
    (hq : michelTruncatedRotationPeriod n θ q) (hperiod : Real.sin ((q : ℝ) * θ) = 0)
    (P : Finset ℂ) (hP : P.card ≤ n) (hnz : ∀ z ∈ P, z ≠ 0) :
    ∃ label : P → Fin n × Fin q, Function.Injective label ∧
      ∀ x y : P, y.val = Michel.phase (Michel.rotation θ) * x.val →
        (label y).1 = (label x).1 ∧
        (label y).2.val = ((label x).2.val + 1) % q := by
  classical
  let ω := Michel.phase (Michel.rotation θ)
  have hω : ω ≠ 0 := Michel.phase_ne_zero (Michel.rotation_ne_zero θ)
  have hp : ω ^ q = 1 := (Michel.phase_rotation_pow_eq_one_iff θ q).2 hperiod
  let starts (x : P) := P.filter (fun r => ∃ k : ℕ, x.val = ω ^ k * r)
  have hnon (x : P) : (starts x).Nonempty :=
    ⟨x.val, Finset.mem_filter.mpr ⟨x.property, 0, by simp⟩⟩
  let chooseRoot (T : Finset ℂ) : ℂ := if h : T.Nonempty then Classical.choose h else 0
  have hroot_mem (x : P) : chooseRoot (starts x) ∈ starts x := by
    simp only [chooseRoot, dite_eq_left (hnon x)]
    exact Classical.choose_spec (hnon x)
  let root (x : P) : P :=
    ⟨chooseRoot (starts x), (Finset.mem_filter.mp (hroot_mem x)).1⟩
  have hdist (x : P) : ∃ k : Fin q, x.val = ω ^ k.val * (root x).val := by
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp (hroot_mem x)).2
    refine ⟨⟨k % q, Nat.mod_lt _ hq.1⟩, ?_⟩
    change x.val = ω ^ (k % q) * (root x).val
    rw [Michel.pow_mod_of_pow_eq_one ω q k hp]
    exact hk
  choose index hidx using hdist
  have hsame (x y : P) (hxy : y.val = ω * x.val) : starts x = starts y := by
    ext r
    simp only [starts, Finset.mem_filter]
    constructor
    · rintro ⟨hr, k, hk⟩
      refine ⟨hr, k + 1, ?_⟩
      rw [hxy, hk, pow_succ]
      ring
    · rintro ⟨hr, k, hk⟩
      refine ⟨hr, (q - 1) + k, ?_⟩
      apply mul_left_cancel₀ hω
      rw [← hxy, hk]
      have hpred : ω * ω ^ (q - 1) = 1 := by
        rw [← pow_succ', show q - 1 + 1 = q from Nat.sub_add_cancel hq.1, hp]
      rw [pow_add, ← mul_assoc, ← mul_assoc, hpred, one_mul]
  obtain ⟨encode⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card P ≤ Fintype.card (Fin n) by simpa using hP)
  let label (x : P) : Fin n × Fin q := (encode (root x), index x)
  refine ⟨label, ?_, ?_⟩
  · intro x y hxy
    have hr : root x = root y := encode.injective (congrArg Prod.fst hxy)
    have hd : index x = index y := congrArg Prod.snd hxy
    apply Subtype.ext
    rw [hidx x, hidx y, hr, hd]
  · intro x y hxy
    have hr : root y = root x := by
      apply Subtype.ext
      exact congrArg chooseRoot (hsame x y hxy).symm
    refine ⟨congrArg encode hr, ?_⟩
    change (index y).val = ((index x).val + 1) % q
    apply Michel.phase_powers_inj hq (index y).isLt (Nat.mod_lt _ hq.1)
    rw [Michel.pow_mod_of_pow_eq_one ω q _ hp]
    apply mul_right_cancel₀ (hnz _ (root x).property)
    rw [← show (root y).val = (root x).val from congrArg Subtype.val hr, ← hidx y, hxy, hidx x, hr,
      pow_succ]
    ring

theorem Michel.phase_set_labeled {n q : ℕ} {θ : ℝ}
    (hq : michelTruncatedRotationPeriod n θ q) (P : Finset ℂ)
    (hP : P.card ≤ n) (hnz : ∀ z ∈ P, z ≠ 0) :
    ∃ label : P → Fin n × Fin q, Function.Injective label ∧
      ∀ x y : P, y.val = Michel.phase (Michel.rotation θ) * x.val →
        (label y).1 = (label x).1 ∧
        (label y).2.val = ((label x).2.val + 1) % q := by
  rcases hq.2.2.1 with he | hp
  · subst q
    exact Michel.phase_paths_labeled hq P hP hnz
  · exact Michel.phase_cycles_labeled hq hp P hP hnz
