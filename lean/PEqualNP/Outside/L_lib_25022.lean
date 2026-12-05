import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25022_aux

theorem colour_parity (j : ℕ) (b : Fin (2 * j + 1) → Bool)
    (hb : ∀ u v : Fin (2 * j + 1), (u.val + 1) % (2 * j + 1) = v.val → b u ≠ b v) :
    ∀ i : ℕ, ∀ hi : i < 2 * j + 1,
      b ⟨i, hi⟩ = (if i % 2 = 0 then b ⟨0, by omega⟩ else !b ⟨0, by omega⟩) := by
  intro i
  induction i with
  | zero => intro hi; simp
  | succ k ih =>
    intro hk
    have hk' : k < 2 * j + 1 := by omega
    have h1 : b ⟨k, hk'⟩ ≠ b ⟨k + 1, hk⟩ :=
      hb ⟨k, hk'⟩ ⟨k + 1, hk⟩ (by simp [Nat.mod_eq_of_lt hk])
    have h2 := ih hk'
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h3 : (k + 1) % 2 = 1 := by omega
      rw [h2, if_pos h] at h1
      rw [if_neg (by omega)]
      cases hx : b ⟨0, by omega⟩ <;> cases hy : b ⟨k + 1, hk⟩ <;> simp_all
    · have h3 : (k + 1) % 2 = 0 := by omega
      rw [h2, if_neg (by omega)] at h1
      rw [if_pos h3]
      cases hx : b ⟨0, by omega⟩ <;> cases hy : b ⟨k + 1, hk⟩ <;> simp_all

end PEqualNP.Outside.L_lib_25022_aux

theorem PEqualNP.Outside.L_lib_25022 : (∀ j : ℕ, ¬ ∃ b : Fin (2 * j + 1) → Bool,
  ∀ u v : Fin (2 * j + 1), (u.val + 1) % (2 * j + 1) = v.val → b u ≠ b v) := by
  intro j ⟨b, hb⟩
  have hlast : 2 * j < 2 * j + 1 := by omega
  have h1 := PEqualNP.Outside.L_lib_25022_aux.colour_parity j b hb (2 * j) hlast
  rw [if_pos (by omega)] at h1
  have h2 : b ⟨2 * j, hlast⟩ ≠ b ⟨0, by omega⟩ :=
    hb ⟨2 * j, hlast⟩ ⟨0, by omega⟩ (by simp)
  exact h2 h1
