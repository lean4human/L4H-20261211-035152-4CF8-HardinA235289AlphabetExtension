import Mathlib

noncomputable def hardinA235289ExtensionCount (n k i : ℕ) : ℕ :=
  Nat.card {a : Fin (n + 1) → Fin (k + 1) → Fin (i + 3) //
    ∀ (r : Fin n) (c : Fin k),
      Int.natAbs (((a r.castSucc c.castSucc).val : ℤ) + ((a r.succ c.succ).val : ℤ) -
        (((a r.castSucc c.succ).val : ℤ) + ((a r.succ c.castSucc).val : ℤ))) = 2 + 2 * i}

def wishpool_target_prop : Prop :=
  ∀ (n k i : ℕ), 1 ≤ n → 1 ≤ k → 5 ≤ i →
    hardinA235289ExtensionCount n k i = hardinA235289ExtensionCount n k 1
