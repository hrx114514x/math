import Suite.PrattResumePressureActualCutCrossing

namespace Pratt
open scoped BigOperators Classical
noncomputable section

def prattCriticalHighStart (Y h p : ℕ) : Prop :=
  ∃ q w, Y≤q ∧ cutoffPrimeWord 2 q w ∧ readPrimePath q w=p ∧ w.length=h

def prattCriticalCrossSuffix (Y len r p : ℕ) : Prop :=
  ∃ v : List ℕ, cutoffPrimeWord 2 r v ∧ Y≤readPrimePath r (v.take 1) ∧
    readPrimePath r v=p ∧ v.length=len

def prattCriticalEarlySeeds (Y j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 (Y-1)).filter (fun q => q.Prime ∧ j≤height q)

/-- Every genuine high terminal of depth h falls into one of the
source's exact deterministic cases, preserving the ordered suffix. -/
theorem prattCriticalTerminal_cases (Y h p : ℕ) (hp : p.Prime) (hh : h≤height p) :
    p<Y ∨ prattCriticalHighStart Y h p ∨
       ∃ j∈Finset.range h, ∃ r∈prattCriticalEarlySeeds Y j, prattCriticalCrossSuffix Y (h-j) r p := by
  classical
  by_cases hlow : p<Y
  · exact Or.inl hlow
  obtain ⟨q,w,hW,hP,hL⟩ := (pratt_exact_height_word_iff p h hp).mp hh
  by_cases hQ : Y≤q
  · exact Or.inr (Or.inl ⟨q,w,hQ,hW,hP,hL⟩)
  have hpY : Y≤readPrimePath q w := by rw [hP]; exact le_of_not_gt hlow
  obtain ⟨j,hj,hR,hH,hCross,hSuffix,hTail⟩ :=
    pratt_actual_cut_crossing_seed_height hW (lt_of_not_ge hQ) hpY
  let r := readPrimePath q (w.take j)
  have hrPrime : r.Prime := (hW.2 j hj.le).2
  have hi : j∈Finset.range h := Finset.mem_range.mpr (hL ▸ hj)
  have hq : r∈prattCriticalEarlySeeds Y j :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrPrime.two_le,by omega⟩,hrPrime,hH⟩
  refine Or.inr (Or.inr ⟨j,hi,r,hq,w.drop j,hSuffix,?_,hTail.trans hP,?_⟩)
  · rw [List.take_add,readPrimePath_append] at hCross
    exact hCross
  · rw [List.length_drop,hL]

/-- Literal finite tail ledger from the manuscript: retained mass
below Y, free-start high paths, and at most one term per (j,seed,top)
in the crossing family. Prime multiplicities are not assumed independent. -/
theorem pratt_critical_finite_cut_ledger (X Y h : ℕ) (σ : ℝ) :
    ∑ p∈Finset.Icc 2 X, prattCriticalTailTerm σ h p ≤
      (∑ p∈(Finset.Icc 2 X).filter (fun p=>p<Y),prattCriticalTailTerm σ h p) +
      (∑ p∈(Finset.Icc 2 X).filter (fun p=>prattCriticalHighStart Y h p),
        prattCriticalMomentTerm 0 σ p) +
      ∑ j∈Finset.range h,∑ r∈prattCriticalEarlySeeds Y j,
        ∑ p∈(Finset.Icc 2 X).filter (fun p=>prattCriticalCrossSuffix Y (h-j) r p),
          prattCriticalMomentTerm 0 σ p := by
  classical
  let T := Finset.Icc 2 X
  let f := prattCriticalMomentTerm 0 σ
  let S (p : ℕ) := if p<Y then prattCriticalTailTerm σ h p else 0
  let G (p : ℕ) := if prattCriticalHighStart Y h p then f p else 0
  let M (j r p : ℕ) := if prattCriticalCrossSuffix Y (h-j) r p then f p else 0
  have M0 (j r p : ℕ) : 0≤M j r p := by dsimp [M]; split <;> first | exact le_rfl | exact prattCriticalMomentTerm_nonneg .. 
  have G0 (p : ℕ) : 0≤G p := by dsimp [G]; split <;> first | exact le_rfl | exact prattCriticalMomentTerm_nonneg ..
  have S0 (p : ℕ) : 0≤S p := by dsimp [S]; split <;> first | exact le_rfl | exact prattCriticalTailTerm_nonneg ..
  have W (p : ℕ) : prattCriticalTailTerm σ h p≤
      S p+G p+∑ j∈Finset.range h,∑ r∈prattCriticalEarlySeeds Y j,M j r p := by
    have H0 : 0≤∑ j∈Finset.range h,∑ r∈prattCriticalEarlySeeds Y j,M j r p :=
      Finset.sum_nonneg (fun j _=>Finset.sum_nonneg (fun r _=>M0 j r p))
    by_cases hh : h≤height p
    · by_cases hp : p.Prime
      · rcases prattCriticalTerminal_cases Y h p hp hh with l|g|⟨j,hj,r,hr,z⟩
        · have eS : S p=prattCriticalTailTerm σ h p := if_pos l
          linarith [G0 p]
        · have eG : G p=f p := if_pos g
          have eT : prattCriticalTailTerm σ h p=f p := if_pos hh
          linarith [S0 p]
        · have eM : M j r p=f p := if_pos z
          have eT : prattCriticalTailTerm σ h p=f p := if_pos hh
          have eB := (Finset.single_le_sum (f:=fun u=>M j u p) (fun u _=>M0 j u p) hr).trans
            (Finset.single_le_sum (f:=fun k=>∑ u∈prattCriticalEarlySeeds Y k,M k u p)
              (fun k _=>Finset.sum_nonneg (fun u _=>M0 k u p)) hj)
          linarith [S0 p,G0 p]
      · rw [prattCriticalTailTerm,if_pos hh,prattCriticalMomentTerm,if_neg hp]
        linarith [S0 p,G0 p]
    · rw [prattCriticalTailTerm,if_neg hh]
      linarith [S0 p,G0 p]
  have ecomm :
      (∑ p∈T,∑ j∈Finset.range h,∑ r∈prattCriticalEarlySeeds Y j,M j r p)=
        ∑ j∈Finset.range h,∑ r∈prattCriticalEarlySeeds Y j,∑ p∈T,M j r p := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _=>Finset.sum_comm)
  have A := Finset.sum_le_sum (s:=T) (fun p _=>W p)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,ecomm] at A
  simpa only [T,S,G,M,f,Finset.sum_filter] using A

#print axioms pratt_critical_finite_cut_ledger
end
end Pratt
