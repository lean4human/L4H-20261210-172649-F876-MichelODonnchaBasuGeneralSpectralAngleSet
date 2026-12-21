import Target
import LineAnchors
import ColorCut

def Michel.colorUsed {n q : ℕ} (color : Fin n → Option (Fin n × Fin q)) (a : Fin n) (k : Fin q) :
    Prop := ∃ v, color v = some (a, k)

theorem Michel.exists_missing_color {n q : ℕ} (color : Fin n → Option (Fin n × Fin q))
    (hq : n < q) (a : Fin n) : ∃ k, ¬ Michel.colorUsed color a k := by
  classical
  by_contra hn
  have h : ∀ k, ∃ v, color v = some (a, k) := by
    intro k
    by_contra hk
    exact hn ⟨k, hk⟩
  choose vertex hv using h
  have hInj : Function.Injective vertex := by
    intro k l hkl
    have he := (hv k).symm.trans (hkl ▸ hv l)
    exact (Prod.mk.inj (Option.some.inj he)).2
  have hcard := Fintype.card_le_of_injective vertex hInj
  simp at hcard
  omega

theorem Michel.color_exponents {n q : ℕ} {θ : ℝ}
    (hq : michelTruncatedRotationPeriod n θ q) (color : Fin n → Option (Fin n × Fin q)) :
    ∃ index : Fin n → Fin q → ℕ,
      (∀ a k, Michel.colorUsed color a k → index a k < q) ∧
      (∀ a, Function.Injective (index a)) ∧
      ∀ a k l, Michel.colorUsed color a k → Michel.colorUsed color a l →
        l.val = (k.val + 1) % q →
        Michel.phase (Michel.rotation θ) ^ index a l =
          Michel.phase (Michel.rotation θ) * Michel.phase (Michel.rotation θ) ^ index a k := by
  classical
  let ω := Michel.phase (Michel.rotation θ)
  by_cases he : q = n + 1
  · have hmiss : ∀ a, ∃ k, ¬ Michel.colorUsed color a k :=
      Michel.exists_missing_color color (by omega)
    choose missing hm using hmiss
    let f (a : Fin n) (k : Fin q) := cutIndex q (missing a).val k.val
    refine ⟨f, ?_, ?_, ?_⟩
    · intro a k _
      exact cutIndex_lt (missing a).isLt k.isLt
    · intro a k l hkl
      exact Fin.ext (cutIndex_injective (missing a).isLt k.isLt l.isLt hkl)
    · intro a k l hk hl hnext
      have hk' : k.val ≠ (missing a).val := fun h => hm a (Fin.ext h ▸ hk)
      have hl' : l.val ≠ (missing a).val := fun h => hm a (Fin.ext h ▸ hl)
      have hcut := consecutiveAfterCut (missing a).isLt k.isLt hk' (by rwa [← hnext])
      rw [← hnext] at hcut
      change ω ^ cutIndex q (missing a).val l.val = ω * ω ^ cutIndex q (missing a).val k.val
      rw [hcut, pow_succ, mul_comm]
  · have hp : ω ^ q = 1 := (Michel.phase_rotation_pow_eq_one_iff θ q).mpr
      (hq.2.2.1.resolve_left he)
    refine ⟨fun _ k => k.val, fun _ k _ => k.isLt, fun _ _ _ h => Fin.ext h, ?_⟩
    intro a k l _ _ hnext
    change ω ^ l.val = ω * ω ^ k.val
    have hkle : k.val + 1 ≤ q := k.isLt
    rcases lt_or_eq_of_le hkle with hlt | heq
    · rw [hnext, Nat.mod_eq_of_lt hlt, pow_succ, mul_comm]
    · rw [hnext, heq, Nat.mod_self, pow_zero, mul_comm, ← pow_succ, heq, hp]
