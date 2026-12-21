import ColorToSpectrum

open Finset

theorem Michel.phase_paths_labeled {n : ℕ} {θ : ℝ}
    (hq : michelTruncatedRotationPeriod n θ (n + 1))
    (P : Finset ℂ) (hP : P.card ≤ n) (hnz : ∀ z ∈ P, z ≠ 0) :
    ∃ label : P → Fin n × Fin (n + 1), Function.Injective label ∧
      ∀ x y : P, y.val = Michel.phase (Michel.rotation θ) * x.val →
        (label y).1 = (label x).1 ∧
        (label y).2.val = ((label x).2.val + 1) % (n + 1) := by
  classical
  let ω := Michel.phase (Michel.rotation θ)
  have hw : ω ≠ 0 := Michel.phase_ne_zero (Michel.rotation_ne_zero θ)
  let back (z : ℂ) (k : ℕ) := z / ω ^ k
  have hback_zero (z : ℂ) : back z 0 = z := by simp [back]
  have hback_step (z : ℂ) (k : ℕ) : back (ω * z) (k + 1) = back z k := by
    simp only [back, pow_succ]
    field_simp
  have hstop (x : P) : ∃ k, k ≤ n ∧ back x.val k ∉ P := by
    by_contra h
    have hm (k : Fin (n + 1)) : back x.val k.val ∈ P := by
      by_contra hn
      exact h ⟨k.val, Nat.le_of_lt_succ k.isLt, hn⟩
    let f (k : Fin (n + 1)) : P := ⟨back x.val k.val, hm k⟩
    have hi : Function.Injective f := by
      intro a b he
      have hh : back x.val a.val = back x.val b.val := congrArg Subtype.val he
      unfold back at hh
      rw [div_eq_div_iff (pow_ne_zero _ hw) (pow_ne_zero _ hw)] at hh
      have hp := mul_left_cancel₀ (hnz _ x.property) hh
      exact Fin.ext (Michel.phase_powers_inj hq b.isLt a.isLt hp).symm
    have hc := Fintype.card_le_of_injective f hi
    simp at hc
    omega
  let depth (x : P) := Nat.find (hstop x)
  have hdepth (x : P) : depth x ≤ n ∧ back x.val (depth x) ∉ P := Nat.find_spec (hstop x)
  have hbefore (x : P) (k : ℕ) (hk : k < depth x) : back x.val k ∈ P := by
    by_contra hn
    exact Nat.find_min (hstop x) hk ⟨(hdepth x).1.trans' hk.le, hn⟩
  have hpos (x : P) : 0 < depth x := by
    by_contra hn
    have he : depth x = 0 := by omega
    exact (hdepth x).2 (by rw [he, hback_zero]; exact x.property)
  have hstep (x y : P) (hy : y.val = ω * x.val) : depth y = depth x + 1 := by
    have hnon : back y.val (depth x + 1) ∉ P := by
      rw [hy, hback_step]
      exact (hdepth x).2
    have hupper : depth y ≤ depth x + 1 := by
      by_contra hn
      exact hnon (hbefore y _ (by omega))
    have hmem (k : ℕ) (hk : k < depth x + 1) : back y.val k ∈ P := by
      cases k with
      | zero => rw [hback_zero]; exact y.property
      | succ k =>
        rw [hy, hback_step]
        exact hbefore x k (by omega)
    by_contra he
    exact (hdepth y).2 (hmem _ (by omega))
  let root (x : P) : P := ⟨back x.val (depth x - 1), hbefore x _ (by have := hpos x; omega)⟩
  have hcard : Fintype.card P ≤ Fintype.card (Fin n) := by simpa using hP
  obtain ⟨encode⟩ := Function.Embedding.nonempty_of_card_le hcard
  let label (x : P) : Fin n × Fin (n + 1) :=
    (encode (root x), ⟨depth x - 1, by have := (hdepth x).1; omega⟩)
  refine ⟨label, ?_, ?_⟩
  · intro x y hxy
    have hr : root x = root y := encode.injective (congrArg Prod.fst hxy)
    have hd : depth x - 1 = depth y - 1 := congrArg (fun a => a.2.val) hxy
    apply Subtype.ext
    have he : back x.val (depth x - 1) = back y.val (depth y - 1) :=
      congrArg Subtype.val hr
    rw [← hd] at he
    exact (div_left_inj' (pow_ne_zero _ hw)).mp he
  · intro x y hy
    have hs := hstep x y hy
    have hidx : depth y - 1 = (depth x - 1) + 1 := by have := hpos x; omega
    have hroot : root y = root x := by
      apply Subtype.ext
      change back y.val (depth y - 1) = back x.val (depth x - 1)
      rw [hy, hidx, hback_step]
    refine ⟨congrArg encode hroot, ?_⟩
    change depth y - 1 = ((depth x - 1) + 1) % (n + 1)
    rw [hidx, Nat.mod_eq_of_lt (by have := (hdepth y).1; omega)]
