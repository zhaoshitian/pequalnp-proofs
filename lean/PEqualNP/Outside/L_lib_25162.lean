import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25162 : (∀ a b : ℕ, 3 ≤ a → 3 ≤ b →
  let w1 : Fin (a + 1) → Fin (a + 1) → Bool := fun (u v : Fin (a + 1)) =>
      if u ≠ v ∧ (u.val = a ∨ v.val = a ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
          (u.val = 0 ∧ v.val + 1 = a) ∨ (v.val = 0 ∧ u.val + 1 = a)) then true else false
  let w2 : Fin (b + 1) → Fin (b + 1) → Bool := fun (u v : Fin (b + 1)) =>
      if u ≠ v ∧ (u.val = b ∨ v.val = b ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
          (u.val = 0 ∧ v.val + 1 = b) ∨ (v.val = 0 ∧ u.val + 1 = b)) then true else false
  let w3 : Fin (a + b) → Fin (a + b) → Bool := fun (u v : Fin (a + b)) =>
      if u ≠ v ∧ (u.val + 1 = a + b ∨ v.val + 1 = a + b ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
          (u.val = 0 ∧ v.val + 2 = a + b) ∨ (v.val = 0 ∧ u.val + 2 = a + b)) then true else false
  ∃ (f1 : Fin (a + 1) → Fin (a + b)) (f2 : Fin (b + 1) → Fin (a + b)) (x1 y1 : Fin (a + 1)) (x2 y2 : Fin (b + 1)),
    w1 x1 y1 = true ∧ w2 x2 y2 = true ∧ f1 x1 = f2 x2 ∧
    (∀ u v, w1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → w3 (f1 u) (f1 v) = true) ∧
    (∀ u v, w2 u v = true → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → w3 (f2 u) (f2 v) = true) ∧
    w3 (f1 y1) (f2 y2) = true) := by
  intro a b ha hb w1 w2 w3
  refine ⟨fun u => ⟨if u.val < a then u.val else a + b - 1, by split_ifs <;> omega⟩,
    fun u => ⟨if u.val = 0 then 0 else if u.val < b then a - 1 + u.val else a + b - 1, by split_ifs <;> omega⟩,
    ⟨0, by omega⟩, ⟨a - 1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [w1, ne_eq, Fin.ext_iff]
    simp only [Fin.val_mk, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not, true_and, and_true, true_or, or_true]
    omega
  · simp only [w2, ne_eq, Fin.ext_iff]
    simp only [Fin.val_mk, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not, true_and, and_true, true_or, or_true]
    omega
  · simp only [Fin.ext_iff, Fin.val_mk]
    split_ifs <;> omega
  · intro u v h n1 n2
    obtain ⟨u, hu⟩ := u
    obtain ⟨v, hv⟩ := v
    simp only [w1, w3, ne_eq, Fin.ext_iff, Fin.val_mk, ite_eq_left_iff, Bool.false_eq_true, imp_false, true_and, and_true, true_or, or_true,
      not_not, Fin.mk.injEq, not_and] at h n1 n2 ⊢
    split_ifs <;> omega
  · intro u v h n1 n2
    obtain ⟨u, hu⟩ := u
    obtain ⟨v, hv⟩ := v
    simp only [w2, w3, ne_eq, Fin.ext_iff, Fin.val_mk, ite_eq_left_iff, Bool.false_eq_true, imp_false, true_and, and_true, true_or, or_true,
      not_not, Fin.mk.injEq, not_and] at h n1 n2 ⊢
    split_ifs <;> omega
  · have h1 : a - 1 < a := by omega
    have h2 : 1 < b := by omega
    simp [w3, Fin.ext_iff, h1, h2] <;> omega
