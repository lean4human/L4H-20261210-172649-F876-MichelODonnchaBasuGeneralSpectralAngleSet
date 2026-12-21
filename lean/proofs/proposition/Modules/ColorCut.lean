import Mathlib

def cutIndex (q missing k : ℕ) : ℕ :=
  if k ≤ missing then k + q - (missing + 1) else k - (missing + 1)

theorem consecutiveAfterCut {q missing k : ℕ} (hm : missing < q) (hk : k < q)
    (hkm : k ≠ missing) (hnext : (k+1)%q ≠ missing) :
    cutIndex q missing ((k+1)%q) = cutIndex q missing k + 1 := by
  have hs : k+1 ≤ q := by omega
  rcases lt_or_eq_of_le hs with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt] at hnext ⊢
    unfold cutIndex
    split <;> split <;> omega
  · rw [heq, Nat.mod_self] at hnext ⊢
    unfold cutIndex
    split <;> split <;> omega


theorem cutIndex_lt {q missing k : ℕ} (hm : missing < q) (hk : k < q) :
    cutIndex q missing k < q := by
  unfold cutIndex
  split <;> omega

theorem cutIndex_injective {q missing x y : ℕ}
    (hm : missing < q) (hx : x < q) (hy : y < q)
    (h : cutIndex q missing x = cutIndex q missing y) : x = y := by
  unfold cutIndex at h
  split at h <;> split at h <;> omega
