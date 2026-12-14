import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Rank

namespace PPTRank.CDChain
open scoped Matrix
set_option maxHeartbeats 1000000

def path (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => if i.val+1=j.val ∨ j.val+1=i.val then 1 else 0

def e (N j : ℕ) : Fin N→ℂ := fun i=>if i.val=j then 1 else 0

theorem e_single (N : ℕ) (j : Fin N) : e N j.val=Pi.single j 1 := by
  funext i
  by_cases h : i=j
  · subst i; simp [e]
  · have H : i.val≠j.val := fun hk=>h (Fin.ext hk)
    simp [e,H,Pi.single_apply,h]

theorem path_step {N j : ℕ} (hj : j<N) :
    path N *ᵥ e N j = e N (j+1) + (if j=0 then 0 else e N (j-1)) := by
  rw [e_single N ⟨j,hj⟩,Matrix.mulVec_single_one]
  funext i
  change (if i.val+1=j ∨ j+1=i.val then 1 else 0) =
    e N (j+1) i + (if j=0 then (0 : Fin N→ℂ) else e N (j-1)) i
  by_cases h : j=0
  · subst j
    by_cases hi : i.val=1
    · simp [e,hi]
    · have hn : ¬ 1=i.val := Ne.symm hi
      simp [e,hi,hn]
  · rw [if_neg h]
    by_cases hi : i.val=j+1
    · have hn : i.val≠j-1 := by omega
      have hh : j+1=i.val := hi.symm
      simp only [e,if_pos hi,if_neg hn,if_pos (Or.inr hh : i.val+1=j ∨ j+1=i.val),add_zero]
    · by_cases hn : i.val=j-1
      · have hh : i.val+1=j := by omega
        simp only [e,if_neg hi,if_pos hn,if_pos (Or.inl hh : i.val+1=j ∨ j+1=i.val),zero_add]
      · have h₁ : i.val+1≠j := by omega
        have h₂ : j+1≠i.val := Ne.symm hi
        simp only [e,if_neg hi,if_neg hn,if_neg (not_or_intro h₁ h₂),zero_add]

/-- The endpoint of a path adjacency matrix is a cyclic coordinate.
Commuting with this actual finite path forces any operator that is
already scalar on its endpoint to be scalar on the entire chain. -/
theorem commutes_path_eq_scalar_of_first_column {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℂ) (c : ℂ)
    (comm : path N * H=H*path N) (h0 : H*ᵥe N 0=c • e N 0) :
    H=c • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have all (j : ℕ) (hj : j<N) : H*ᵥe N j=c • e N j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => exact h0
      | succ j =>
        have hj' : j<N := by omega
        have S := path_step hj'
        have Eq : path N *ᵥ (H*ᵥe N j)=H*ᵥ(path N*ᵥe N j) := by
          rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,comm]
        rw [ih j (by omega) hj',Matrix.mulVec_smul,S,Matrix.mulVec_add,smul_add] at Eq
        by_cases hz : j=0
        · simpa only [if_pos hz,smul_zero,Matrix.mulVec_zero,add_zero] using Eq.symm
        · have hh := ih (j-1) (by omega) (by omega)
          rw [if_neg hz,hh] at Eq
          exact add_right_cancel Eq.symm
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [←e_single,all i.val i.isLt,Matrix.smul_mulVec_assoc,Matrix.one_mulVec]

end PPTRank.CDChain

#print axioms PPTRank.CDChain.path_step
#print axioms PPTRank.CDChain.commutes_path_eq_scalar_of_first_column

