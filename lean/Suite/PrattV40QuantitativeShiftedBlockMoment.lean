import Suite.PrattV40QuantitativeShiftedHistorySplit

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

def sourceBlockTally (B : ℕ) (E : List ℕ→Prop) :
    ℕ → List ℕ → ℕ
  | 0,_ => 0
  | k+1,l => (if E (l.take B) then 1 else 0)+sourceBlockTally B E k (l.drop B)

theorem source_block_tally_append (B k : ℕ) (E : List ℕ→Prop) (u v : List ℕ)
    (h : u.length=B) :
    sourceBlockTally B E (k+1) (u++v) =
      (if E u then 1 else 0)+sourceBlockTally B E k v := by
  simp [sourceBlockTally,←h]

theorem source_shift_block_moment
    {P S : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (s : ℝ) (B : ℕ) (E : List ℕ→Prop) (θ U C : ℝ≥0∞)
    (hU : ∀ b : Pratt.PrattFKLState P,∀ n,
      (∑ u : ShiftHistory P S hP n b,shiftWordWeight s (shiftHistoryWord hP n b u))≤U^n)
    (hC : ∀ b : Pratt.PrattFKLState P,
      (∑ u : ShiftHistory P S hP B b,
        shiftWordWeight s (shiftHistoryWord hP B b u) *
          (if E (shiftHistoryWord hP B b u) then θ else 1))≤C) :
    ∀ k r b,(∑ u : ShiftHistory P S hP (r+k*B) b,
      shiftWordWeight s (shiftHistoryWord hP (r+k*B) b u) *
        θ^(sourceBlockTally B E k (shiftHistoryWord hP (r+k*B) b u)))≤C^k*U^r := by
  intro k
  induction k with
  | zero =>
    intro r b
    rw [Nat.zero_mul,Nat.add_zero]
    simpa only [sourceBlockTally,pow_zero,mul_one,one_mul] using hU b r
  | succ k ih =>
    intro r b
    have he : r+(k+1)*B = (r+k*B)+B := by rw [Nat.succ_mul,Nat.add_assoc]
    rw [he]
    let A := ShiftHistory P S hP B b
    let tail (a : A) := ShiftHistory P S hP (r+k*B) (shiftHistoryEndpoint hP B b a)
    let split := splitShiftHistory (S:=S) hP (r+k*B) B b
    let f (u : ShiftHistory P S hP ((r+k*B)+B) b) :=
      shiftWordWeight s (shiftHistoryWord hP ((r+k*B)+B) b u) *
      θ^(sourceBlockTally B E (k+1) (shiftHistoryWord hP ((r+k*B)+B) b u))
    let K (a : A) :=
      shiftWordWeight s (shiftHistoryWord hP B b a) * (if E (shiftHistoryWord hP B b a) then θ else 1)
    let L (a : A) (v : tail a) :=
      shiftWordWeight s (shiftHistoryWord hP (r+k*B) (shiftHistoryEndpoint hP B b a) v) *
      θ^(sourceBlockTally B E k (shiftHistoryWord hP (r+k*B) (shiftHistoryEndpoint hP B b a) v))
    change (∑ u,f u)≤_
    have HF (a : A) (v : tail a) : f (split.symm ⟨a,v⟩) = K a * L a v := by
      dsimp only [f,split,K,L]
      rw [splitShiftHistory_word_join,source_block_tally_append _ _ _ _ _
        (shiftHistoryWord_length hP B b a),shiftWordWeight_append,pow_add]
      by_cases hE : E (shiftHistoryWord hP B b a) <;> simp [hE] <;> ac_rfl
    calc
      _ = ∑ q : Σ a : A,tail a,f (split.symm q) :=
        Fintype.sum_equiv split f _ (fun t=>by simp)
      _ = ∑ a : A,K a * (∑ v : tail a,L a v) := by
        rw [Fintype.sum_sigma]
        simp only [HF,Finset.mul_sum]
      _ ≤ ∑ a : A,K a*(C^k*U^r) :=
        Finset.sum_le_sum (fun a _=>mul_le_mul_left' (ih r (shiftHistoryEndpoint hP B b a)) _)
      _ ≤ _ := by
        rw [←Finset.sum_mul,pow_succ',mul_assoc]
        exact mul_le_mul_right' (hC b) _

theorem source_shift_block_tilt_bound
    {P S : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (s : ℝ) (B : ℕ) (E : List ℕ→Prop) (θ U D : ℝ≥0∞)
    (hU : ∀ b : Pratt.PrattFKLState P,∀ n,
      (∑ u : ShiftHistory P S hP n b,shiftWordWeight s (shiftHistoryWord hP n b u))≤U^n)
    (hE : ∀ b : Pratt.PrattFKLState P,
      (∑ u : ShiftHistory P S hP B b,
        if E (shiftHistoryWord hP B b u) then shiftWordWeight s (shiftHistoryWord hP B b u) else 0)≤D) :
    ∀ k r b,(∑ u : ShiftHistory P S hP (r+k*B) b,
      shiftWordWeight s (shiftHistoryWord hP (r+k*B) b u) *
        θ^(sourceBlockTally B E k (shiftHistoryWord hP (r+k*B) b u)))≤(U^B+θ*D)^k*U^r := by
  apply source_shift_block_moment hP s B E θ U _ hU
  intro b
  have h (u : ShiftHistory P S hP B b) :
    shiftWordWeight s (shiftHistoryWord hP B b u)*(if E (shiftHistoryWord hP B b u) then θ else 1) ≤
    shiftWordWeight s (shiftHistoryWord hP B b u) +
      θ*(if E (shiftHistoryWord hP B b u) then shiftWordWeight s (shiftHistoryWord hP B b u) else 0) := by
    split <;> simp [mul_comm] 
  refine (Finset.sum_le_sum (fun u _=>h u)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  exact add_le_add (hU b B) (mul_le_mul_left' (hE b) θ)

#print axioms source_shift_block_tilt_bound
end
end QuantitativePratt
