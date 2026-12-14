import Suite.PrattResumeActualPathWords
import Suite.PrattResumeActualStateModulo

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000

private theorem coprime_congr_mod (P : ℕ) {q r : ℕ} (H : Nat.ModEq P q r) :
    q.Coprime P ↔ r.Coprime P := by
  rw [← pratt_mod_coprime P q,← pratt_mod_coprime P r]
  rw [show q%P=r%P from H]

theorem prattPathWordSet_modEq (M : Finset ℕ) (P n q r : ℕ) (H : Nat.ModEq P q r) :
    prattPathWordSet M (fun p=>p.Coprime P) n q =
      prattPathWordSet M (fun p=>p.Coprime P) n r := by
  induction n generalizing q r with
  | zero => rfl
  | succ n ih =>
    have HE (m : ℕ) : Nat.ModEq P (m*q+1) (m*r+1) := (H.mul_left m).add_right 1
    have EQ : M.filter (fun m=>(m*q+1).Coprime P) = M.filter (fun m=>(m*r+1).Coprime P) := by
      ext m
      simp only [Finset.mem_filter,coprime_congr_mod P (HE m)]
    simp only [prattPathWordSet]
    rw [EQ]
    simp only [ih _ _ (HE _)]

theorem prattSpecialPathWordSet_modEq (A M : Finset ℕ) (P n q r : ℕ) (H : Nat.ModEq P q r) :
    prattSpecialPathWordSet A M (fun p=>p.Coprime P) n q =
      prattSpecialPathWordSet A M (fun p=>p.Coprime P) n r := by
  have HE (m : ℕ) : Nat.ModEq P (m*q+1) (m*r+1) := (H.mul_left m).add_right 1
  have EQ : A.filter (fun m=>(m*q+1).Coprime P) = A.filter (fun m=>(m*r+1).Coprime P) := by
    ext m
    simp only [Finset.mem_filter,coprime_congr_mod P (HE m)]
  simp only [prattSpecialPathWordSet]
  rw [EQ]
  simp only [prattPathWordSet_modEq M P n _ _ (HE _)]

theorem pratt_prime_cutoff_coprime (Y q : ℕ) (hq : q.Prime) (hY : Y<q) :
    q.Coprime (prattCutoffModulus Y) := by
  unfold prattCutoffModulus
  apply Nat.Coprime.prod_right
  intro p hp
  obtain ⟨hp₁,hp₂⟩:=Finset.mem_filter.mp hp
  have hle : p≤Y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₁)
  exact (hq.coprime_iff_not_dvd).mpr (fun hd=> (not_le_of_gt (hle.trans_lt hY)) (Nat.le_of_dvd hp₂.pos hd))

/-- The local sieve admits every actual prime path from above the cutoff,
    at its own actual rooted affine labels. -/
theorem pratt_prime_path_words_subset_local (M : Finset ℕ) (Y n q : ℕ)
    (hY : Y<q) (hM : ∀ m∈M,0<m) :
    prattPathWordSet M Nat.Prime n q⊆
      prattPathWordSet M (fun p=>p.Coprime (prattCutoffModulus Y)) n q := by
  induction n generalizing q with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    intro z hz
    simp only [prattPathWordSet,Finset.mem_biUnion,Finset.mem_image] at hz ⊢
    obtain ⟨m,hm,w,hw,rfl⟩:=hz
    have hp := (Finset.mem_filter.mp hm).2
    have hq' : Y<m*q+1 := by
      have HH := Nat.mul_le_mul_right q (hM m (Finset.mem_filter.mp hm).1)
      rw [Nat.one_mul] at HH
      omega
    exact ⟨m,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,pratt_prime_cutoff_coprime Y _ hp hq'⟩,
      w,ih _ hq' hw,rfl⟩

theorem pratt_prime_special_words_subset_local (A M : Finset ℕ) (Y n q : ℕ)
    (hY : Y<q) (hM : ∀ m∈M,0<m) (hA : ∀ m∈A,0<m) :
    prattSpecialPathWordSet A M Nat.Prime n q⊆
      prattSpecialPathWordSet A M (fun p=>p.Coprime (prattCutoffModulus Y)) n q := by
  intro z hz
  simp only [prattSpecialPathWordSet,Finset.mem_biUnion,Finset.mem_image] at hz ⊢
  obtain ⟨m,hm,w,hw,rfl⟩:=hz
  have hp := (Finset.mem_filter.mp hm).2
  have hq' : Y<m*q+1 := by
    have HH := Nat.mul_le_mul_right q (hA m (Finset.mem_filter.mp hm).1)
    rw [Nat.one_mul] at HH
    omega
  exact ⟨m,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,pratt_prime_cutoff_coprime Y _ hp hq'⟩,
    w,pratt_prime_path_words_subset_local M Y n _ hq' hM hw,rfl⟩

#print axioms prattSpecialPathWordSet_modEq
#print axioms pratt_prime_special_words_subset_local
end
end Pratt
