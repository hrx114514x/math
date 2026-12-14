import Mathlib.Data.Sym.Card
import Mathlib.Tactic
namespace LeanSuite.PPTSlot
noncomputable section
variable {B : Type} [LinearOrder B]

def seedSymInf (s : Sym2 B) : B := Sym2.lift ⟨min,min_comm⟩ s
def seedSymSup (s : Sym2 B) : B := Sym2.lift ⟨max,max_comm⟩ s
theorem seedSymInf_le (s : Sym2 B) : seedSymInf s≤seedSymSup s := by
  induction s using Sym2.ind with
  | _ a b => exact min_le_max

theorem seedSym_eq {s t : Sym2 B} (h₁ : seedSymInf s=seedSymInf t) (h₂ : seedSymSup s=seedSymSup t) : s=t := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      change min a b=min c d at h₁
      change max a b=max c d at h₂
      apply Sym2.mk_eq_mk_iff.mpr
      rcases le_total a b with e|e
      · rcases le_total c d with f|f
        · rw [min_eq_left e,min_eq_left f] at h₁
          rw [max_eq_right e,max_eq_right f] at h₂
          exact Or.inl (Prod.ext h₁ h₂)
        · rw [min_eq_left e,min_eq_right f] at h₁
          rw [max_eq_right e,max_eq_left f] at h₂
          exact Or.inr (Prod.ext h₁ h₂)
      · rcases le_total c d with f|f
        · rw [min_eq_right e,min_eq_left f] at h₁
          rw [max_eq_left e,max_eq_right f] at h₂
          exact Or.inr (Prod.ext h₂ h₁)
        · rw [min_eq_right e,min_eq_right f] at h₁
          rw [max_eq_left e,max_eq_left f] at h₂
          exact Or.inl (Prod.ext h₂ h₁)

def seedSourceBaseZT (d : B→ℝ) (s : Sym2 B) : ℝ×ℝ :=
  if (seedSymInf s)=(seedSymSup s) then (-2*(d (seedSymInf s))^2,d (seedSymInf s))
  else (d (seedSymInf s)*d (seedSymSup s),-(d (seedSymInf s)+d (seedSymSup s)))

theorem seedSourceBaseZT_injective (d : B→ℝ) (dp : ∀ i,0<d i) (hd : Function.Injective d) :
    Function.Injective (seedSourceBaseZT d) := by
  intro p q e
  by_cases hp : (seedSymInf p)=(seedSymSup p) <;> by_cases hq : (seedSymInf q)=(seedSymSup q)
  · have h : d (seedSymInf p)=d (seedSymInf q) := by
      simpa only [seedSourceBaseZT,hp,hq,if_true,Prod.snd] using congrArg Prod.snd e
    exact seedSym_eq (hd h) (hp.symm.trans ((hd h).trans hq))
  · have h : d (seedSymInf p)=-(d (seedSymInf q)+d (seedSymSup q)) := by
      simpa only [seedSourceBaseZT,hp,hq,if_true,if_false,Prod.snd] using congrArg Prod.snd e
    linarith [dp (seedSymInf p),dp (seedSymInf q),dp (seedSymSup q)]
  · have h : -(d (seedSymInf p)+d (seedSymSup p))=d (seedSymInf q) := by
      simpa only [seedSourceBaseZT,hp,hq,if_true,if_false,Prod.snd] using congrArg Prod.snd e
    linarith [dp (seedSymInf p),dp (seedSymSup p),dp (seedSymInf q)]
  · have hs : d (seedSymInf p)+d (seedSymSup p)=d (seedSymInf q)+d (seedSymSup q) := by
      have h : -(d (seedSymInf p)+d (seedSymSup p))=-(d (seedSymInf q)+d (seedSymSup q)) := by
        simpa only [seedSourceBaseZT,hp,hq,if_false,Prod.snd] using congrArg Prod.snd e
      linarith
    have hq' : d (seedSymInf p)*d (seedSymSup p)=d (seedSymInf q)*d (seedSymSup q) := by
      simpa only [seedSourceBaseZT,hp,hq,if_false,Prod.fst] using congrArg Prod.fst e
    have f : (d (seedSymInf p)-d (seedSymInf q))*(d (seedSymInf p)-d (seedSymSup q))=0 := by
      calc
        _ = (d (seedSymInf p))^2-d (seedSymInf p)*(d (seedSymInf q)+d (seedSymSup q))+d (seedSymInf q)*d (seedSymSup q) := by ring
        _ = 0 := by rw [←hs,←hq']; ring
    rcases mul_eq_zero.mp f with le|ri
    · have ef := sub_eq_zero.mp le
      have eg : d (seedSymSup p)=d (seedSymSup q) := by linarith
      exact seedSym_eq (hd ef) (hd eg)
    · have ef := sub_eq_zero.mp ri
      have eg : d (seedSymSup p)=d (seedSymInf q) := by linarith
      have eq : (seedSymInf p)=(seedSymSup p) := le_antisymm (seedSymInf_le p) (by rw [hd ef,hd eg]; exact seedSymInf_le q)
      exact False.elim (hp eq)

theorem seedSourceLabel_card [Fintype B] :
    Fintype.card (Sym2 B)=Fintype.card B*(Fintype.card B+1)/2 := by
  rw [Sym2.card,Nat.choose_two_right,Nat.add_sub_cancel]
  rw [Nat.mul_comm]

#print axioms seedSourceBaseZT_injective
#print axioms seedSourceLabel_card
end
end LeanSuite.PPTSlot
