import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    -- First deposit: reserves become exactly (a0, a1), shares = sqrt (a0*a1).
    simp only [addLiq, hs, ite_true, hr0, hr1, Nat.zero_add]
    constructor
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a0 / Nat.sqrt (a0 * a1) ≤ a0
      rw [Nat.min_self]
      exact Nat.div_le_of_le_mul (Nat.mul_le_mul (Nat.le_refl _) (Nat.le_refl _))
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a1 / Nat.sqrt (a0 * a1) ≤ a1
      rw [Nat.min_self]
      exact Nat.div_le_of_le_mul (Nat.mul_le_mul (Nat.le_refl _) (Nat.le_refl _))
  · -- Later deposit: minted m ≤ a_i * shares / r_i, so m * r_i ≤ a_i * shares,
    -- hence m * (r_i + a_i) ≤ a_i * (shares + m).
    simp only [addLiq, hs, ite_false]
    generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have key : ∀ (a r : Nat), m ≤ a * p.shares / r → m * r ≤ a * p.shares := by
      intro a r hle
      by_cases hr : r = 0
      · simp [hr]
      · have h := Nat.div_mul_le_self (a * p.shares) r
        have h2 : m * r ≤ (a * p.shares / r) * r := Nat.mul_le_mul_right r hle
        omega
    have k0 : m * p.r0 ≤ a0 * p.shares := key a0 p.r0 (hm ▸ Nat.min_le_left _ _)
    have k1 : m * p.r1 ≤ a1 * p.shares := key a1 p.r1 (hm ▸ Nat.min_le_right _ _)
    constructor
    · show min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0
      rw [Nat.min_eq_left (by omega : m ≤ p.shares + m)]
      apply Nat.div_le_of_le_mul
      have : m * (p.r0 + a0) = m * p.r0 + m * a0 := Nat.mul_add m p.r0 a0
      have : a0 * (p.shares + m) = a0 * p.shares + a0 * m := Nat.mul_add a0 p.shares m
      have hc : (p.shares + m) * a0 = a0 * (p.shares + m) := Nat.mul_comm _ _
      have hm0 : m * a0 = a0 * m := Nat.mul_comm _ _
      omega
    · show min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
      rw [Nat.min_eq_left (by omega : m ≤ p.shares + m)]
      apply Nat.div_le_of_le_mul
      have : m * (p.r1 + a1) = m * p.r1 + m * a1 := Nat.mul_add m p.r1 a1
      have : a1 * (p.shares + m) = a1 * p.shares + a1 * m := Nat.mul_add a1 p.shares m
      have hc : (p.shares + m) * a1 = a1 * (p.shares + m) := Nat.mul_comm _ _
      have hm1 : m * a1 = a1 * m := Nat.mul_comm _ _
      omega
