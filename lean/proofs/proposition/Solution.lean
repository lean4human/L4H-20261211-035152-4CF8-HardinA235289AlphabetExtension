-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235289Alphabet

-- The cardinality argument from the pinned HardinA235289Alphabet proof
-- applies to every positive alphabet parameter.

private abbrev hardinExtensionGrid (i n k : ℕ) := Fin (n + 1) → Fin (k + 1) → Fin (i + 3)

private def hardinExtensionLegal {i n k : ℕ} (a : hardinExtensionGrid i n k) : Prop :=
  ∀ (r : Fin n) (c : Fin k),
    Int.natAbs (((a r.castSucc c.castSucc).val : ℤ) + ((a r.succ c.succ).val : ℤ) -
      (((a r.castSucc c.succ).val : ℤ) + ((a r.succ c.castSucc).val : ℤ))) = 2 + 2 * i

private def hardinExtensionBlock {i n k : ℕ} (a : hardinExtensionGrid i n k)
    (r : Fin n) (c : Fin k) : ℕ :=
  (a r.castSucc c.castSucc).val + (a r.castSucc c.succ).val +
    (a r.succ c.castSucc).val + (a r.succ c.succ).val

private def hardinExtensionMixed {i n k : ℕ} (a : hardinExtensionGrid i n k) : Prop :=
  ∀ r c, hardinExtensionBlock a r c = 2 ∨ hardinExtensionBlock a r c = 4 * (i + 2) - 2

private def hardinExtensionLow {i n k : ℕ} (a : hardinExtensionGrid i n k) : Prop :=
  ∀ r c, hardinExtensionBlock a r c = 2

private def hardinExtensionHigh {i n k : ℕ} (a : hardinExtensionGrid i n k) : Prop :=
  ∀ r c, hardinExtensionBlock a r c = 4 * (i + 2) - 2

private def hardinExtensionChecker {i n k : ℕ} (a : hardinExtensionGrid i n k) : hardinExtensionGrid i n k :=
  fun r c => if (r.val + c.val) % 2 = 0 then (a r c).rev else a r c

private theorem hardinExtensionCheckerInvolutive {i n k : ℕ} (a : hardinExtensionGrid i n k) :
    hardinExtensionChecker (hardinExtensionChecker a) = a := by
  funext r c
  by_cases h : (r.val + c.val) % 2 = 0 <;> simp [hardinExtensionChecker, h]

private theorem hardinExtensionCheckerIff {i n k : ℕ} (a : hardinExtensionGrid i n k) :
    hardinExtensionLegal a ↔ hardinExtensionMixed (hardinExtensionChecker a) := by
  unfold hardinExtensionLegal hardinExtensionMixed
  refine forall_congr' fun r => forall_congr' fun c => ?_
  rw [Int.natAbs_eq_iff]
  simp only [hardinExtensionBlock, hardinExtensionChecker, Fin.val_castSucc, Fin.val_succ]
  have h₁ := (a r.castSucc c.castSucc).isLt
  have h₂ := (a r.castSucc c.succ).isLt
  have h₃ := (a r.succ c.castSucc).isLt
  have h₄ := (a r.succ c.succ).isLt
  by_cases h : (r.val + c.val) % 2 = 0
  · have hright : (r.val + (c.val + 1)) % 2 ≠ 0 := by omega
    have hdown : (r.val + 1 + c.val) % 2 ≠ 0 := by omega
    have hdiag : (r.val + 1 + (c.val + 1)) % 2 = 0 := by omega
    simp only [h, hright, hdown, hdiag, ite_true, ite_false, Fin.val_rev]
    omega
  · have hright : (r.val + (c.val + 1)) % 2 = 0 := by omega
    have hdown : (r.val + 1 + c.val) % 2 = 0 := by omega
    have hdiag : (r.val + 1 + (c.val + 1)) % 2 ≠ 0 := by omega
    simp only [h, hright, hdown, hdiag, ite_true, ite_false, Fin.val_rev]
    omega

private def hardinExtensionCheckerEquiv (i n k : ℕ) :
    {a : hardinExtensionGrid i n k // hardinExtensionLegal a} ≃
      {a : hardinExtensionGrid i n k // hardinExtensionMixed a} where
  toFun a := ⟨hardinExtensionChecker a.1, (hardinExtensionCheckerIff a.1).mp a.2⟩
  invFun a := ⟨hardinExtensionChecker a.1, (hardinExtensionCheckerIff (hardinExtensionChecker a.1)).mpr (by
    rw [hardinExtensionCheckerInvolutive]
    exact a.2)⟩
  left_inv a := Subtype.ext (hardinExtensionCheckerInvolutive a.1)
  right_inv a := Subtype.ext (hardinExtensionCheckerInvolutive a.1)

private theorem hardinExtensionVertical {i n k : ℕ} (hi : 1 ≤ i) {a : hardinExtensionGrid i (n + 1) k}
    (h : hardinExtensionMixed a) (r : Fin n) (c : Fin k) :
    hardinExtensionBlock a r.castSucc c = hardinExtensionBlock a r.succ c := by
  have htop := h r.castSucc c
  have hbottom := h r.succ c
  have hedge : r.castSucc.succ = r.succ.castSucc := Fin.ext rfl
  have h₁ := (a r.castSucc.castSucc c.castSucc).isLt
  have h₂ := (a r.castSucc.castSucc c.succ).isLt
  have h₃ := (a r.succ.succ c.castSucc).isLt
  have h₄ := (a r.succ.succ c.succ).isLt
  simp only [hardinExtensionBlock, hedge] at htop hbottom ⊢
  omega

private theorem hardinExtensionHorizontal {i n k : ℕ} (hi : 1 ≤ i) {a : hardinExtensionGrid i n (k + 1)}
    (h : hardinExtensionMixed a) (r : Fin n) (c : Fin k) :
    hardinExtensionBlock a r c.castSucc = hardinExtensionBlock a r c.succ := by
  have hleft := h r c.castSucc
  have hright := h r c.succ
  have hedge : c.castSucc.succ = c.succ.castSucc := Fin.ext rfl
  have h₁ := (a r.castSucc c.castSucc.castSucc).isLt
  have h₂ := (a r.succ c.castSucc.castSucc).isLt
  have h₃ := (a r.castSucc c.succ.succ).isLt
  have h₄ := (a r.succ c.succ.succ).isLt
  simp only [hardinExtensionBlock, hedge] at hleft hright ⊢
  omega

private theorem hardinExtensionUniform {i n k : ℕ} (hi : 1 ≤ i) {a : hardinExtensionGrid i (n + 1) (k + 1)}
    (h : hardinExtensionMixed a) : hardinExtensionLow a ∨ hardinExtensionHigh a := by
  have same (r : Fin (n + 1)) (c : Fin (k + 1)) :
      hardinExtensionBlock a r c = hardinExtensionBlock a 0 0 := by
    calc
      hardinExtensionBlock a r c = hardinExtensionBlock a 0 c :=
        D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235289Recurrence.fin_constant
          (fun row => hardinExtensionBlock a row c) (fun row => hardinExtensionVertical hi h row c) r
      _ = hardinExtensionBlock a 0 0 :=
        D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235289Recurrence.fin_constant
          (hardinExtensionBlock a 0) (hardinExtensionHorizontal hi h 0) c
  rcases h 0 0 with low | high
  · exact Or.inl fun r c => (same r c).trans low
  · exact Or.inr fun r c => (same r c).trans high

private noncomputable def hardinExtensionSplit (i n k : ℕ) (hi : 1 ≤ i) :
    {a : hardinExtensionGrid i (n + 1) (k + 1) // hardinExtensionMixed a} ≃
      ({a : hardinExtensionGrid i (n + 1) (k + 1) // hardinExtensionLow a} ⊕
        {a : hardinExtensionGrid i (n + 1) (k + 1) // hardinExtensionHigh a}) := by
  classical
  refine
    { toFun := fun a => if h : hardinExtensionLow a.1 then Sum.inl ⟨a.1, h⟩
        else Sum.inr ⟨a.1, (hardinExtensionUniform hi a.2).resolve_left h⟩
      invFun := fun
        | .inl a => ⟨a.1, fun r c => Or.inl (a.2 r c)⟩
        | .inr a => ⟨a.1, fun r c => Or.inr (a.2 r c)⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro a
    by_cases h : hardinExtensionLow a.1 <;> simp [h]
  · rintro (a | a)
    · simp [a.2]
    · have h : ¬ hardinExtensionLow a.1 := fun low => by
        have hlow := low 0 0
        have hhigh := a.2 0 0
        omega
      simp [h]

private def hardinExtensionComplement {i n k : ℕ} (a : hardinExtensionGrid i n k) : hardinExtensionGrid i n k :=
  fun r c => (a r c).rev

private theorem hardinExtensionComplementInvolutive {i n k : ℕ} (a : hardinExtensionGrid i n k) :
    hardinExtensionComplement (hardinExtensionComplement a) = a := by
  funext r c
  simp [hardinExtensionComplement]

private theorem hardinExtensionComplementBlock {i n k : ℕ} (a : hardinExtensionGrid i n k) (r : Fin n) (c : Fin k) :
    hardinExtensionBlock (hardinExtensionComplement a) r c + hardinExtensionBlock a r c = 4 * (i + 2) := by
  have h₁ := (a r.castSucc c.castSucc).isLt
  have h₂ := (a r.castSucc c.succ).isLt
  have h₃ := (a r.succ c.castSucc).isLt
  have h₄ := (a r.succ c.succ).isLt
  simp only [hardinExtensionComplement, hardinExtensionBlock, Fin.val_rev]
  omega

private def hardinExtensionComplementEquiv (i n k : ℕ) :
    {a : hardinExtensionGrid i n k // hardinExtensionLow a} ≃
      {a : hardinExtensionGrid i n k // hardinExtensionHigh a} where
  toFun a := ⟨hardinExtensionComplement a.1, fun r c => by
    have total := hardinExtensionComplementBlock a.1 r c
    have low := a.2 r c
    omega⟩
  invFun a := ⟨hardinExtensionComplement a.1, fun r c => by
    have total := hardinExtensionComplementBlock a.1 r c
    have high := a.2 r c
    omega⟩
  left_inv a := Subtype.ext (hardinExtensionComplementInvolutive a.1)
  right_inv a := Subtype.ext (hardinExtensionComplementInvolutive a.1)

private theorem hardinExtensionLowEntry {i n k : ℕ}
    (a : {a : hardinExtensionGrid i (n + 1) (k + 1) // hardinExtensionLow a})
    (r : Fin (n + 2)) (c : Fin (k + 2)) : (a.1 r c).val < 3 := by
  obtain ⟨r', hr⟩ := D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235289Alphabet.inPair r
  obtain ⟨c', hc⟩ := D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235289Alphabet.inPair c
  have sum := a.2 r' c'
  unfold hardinExtensionBlock at sum
  rcases hr with rfl | rfl <;> rcases hc with rfl | rfl <;> omega

/-- The sum-two arrays are equivalent to sum-two arrays over Fin 3. -/
private def hardinExtensionLowEquiv (i n k : ℕ) :
    {a : hardinExtensionGrid i (n + 1) (k + 1) // hardinExtensionLow a} ≃
      {a : hardinExtensionGrid 0 (n + 1) (k + 1) // hardinExtensionLow a} where
  toFun a := ⟨fun r c => ⟨(a.1 r c).val, hardinExtensionLowEntry a r c⟩, fun r c => a.2 r c⟩
  invFun a := ⟨fun r c => Fin.castLE (by omega) (a.1 r c), fun r c => a.2 r c⟩
  left_inv a := Subtype.ext (by
    funext r c
    apply Fin.ext
    rfl)
  right_inv a := Subtype.ext (by
    funext r c
    apply Fin.ext
    rfl)

private theorem hardinExtensionCountEq (i n k : ℕ) (hi : 1 ≤ i) :
    Nat.card {a : hardinExtensionGrid i (n + 1) (k + 1) // hardinExtensionLegal a} =
      2 * Nat.card {a : hardinExtensionGrid 0 (n + 1) (k + 1) // hardinExtensionLow a} := by
  rw [Nat.card_congr (hardinExtensionCheckerEquiv i _ _),
    Nat.card_congr (hardinExtensionSplit i n k hi), Nat.card_sum,
    ← Nat.card_congr (hardinExtensionComplementEquiv i (n + 1) (k + 1)),
    Nat.card_congr (hardinExtensionLowEquiv i n k), two_mul]

theorem wishpool_solution : wishpool_target_prop := by
  intro n k i hn hk hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  change Nat.card {a : hardinExtensionGrid i (n + 1) (k + 1) // hardinExtensionLegal a} =
    Nat.card {a : hardinExtensionGrid 1 (n + 1) (k + 1) // hardinExtensionLegal a}
  exact (hardinExtensionCountEq i n k (by omega)).trans (hardinExtensionCountEq 1 n k (by omega)).symm
