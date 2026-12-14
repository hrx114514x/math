import Suite.PrattV14ResidueIntervalCount
import Suite.PrattResumePressureExplicitInputs
import Mathlib.Data.Finset.Sort

namespace Pratt
open scoped BigOperators Classical
noncomputable section

def prattLiteralProgressionPrimeSet (X d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun p=>p.Prime ∧ p%d=1)

private theorem order_emb_prefix_interval (s : Finset ℕ) (a : ℕ) :
    ∃ θ≤s.card, ∀ i : Fin s.card, s.orderEmbOfFin rfl i≤a ↔ i.val<θ := by
  let Q := (Finset.univ : Finset (Fin s.card)).filter (fun i=>s.orderEmbOfFin rfl i≤a)
  let θ := Q.sup (fun i=>i.val+1)
  refine ⟨θ,Finset.sup_le_iff.mpr (fun i _=>i.isLt),?_⟩
  intro i
  constructor
  · intro hi
    exact Finset.le_sup (f:=fun j : Fin s.card=>j.val+1)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩ : i∈Q)
  · intro hi
    obtain ⟨j,hj,hij⟩ := (Finset.le_sup_iff (f:=fun j : Fin s.card=>j.val+1)
      (a:=i.val+1) (show (0:ℕ) < i.val+1 by omega)).mp hi
    exact ((s.orderEmbOfFin rfl).monotone
      (show i≤j from Fin.le_def.mpr (Nat.le_of_succ_le_succ hij))).trans
      (Finset.mem_filter.mp hj).2

def prattLiteralProgressionStripeRadius (s : Finset ℕ) (a b J r : ℕ) : Finset (Fin s.card) :=
  Finset.univ.filter (fun i=>a<s.orderEmbOfFin rfl i ∧ s.orderEmbOfFin rfl i≤b ∧ i.val%J=r)

/-- The manuscript's selected every-Jth primes are taken from the
same increasing enumeration, not repeatedly enumerated anew inside
each interval. The literal stripe differs from one Jth of the
actual unstriped interval count by at most 1. -/
theorem pratt_literal_progression_stripe_discrepancy (X d a b J r : ℕ)
    (hAB : a≤b) (hJ : 0<J) (hr : r<J) :
    let s := prattLiteralProgressionPrimeSet X d
    |((prattLiteralProgressionStripeRadius s a b J r).card:ℝ)-
      ((s.filter (fun p=>a<p ∧ p≤b)).card:ℝ)/(J:ℝ)|≤1 := by
  classical
  dsimp
  let s := prattLiteralProgressionPrimeSet X d
  obtain ⟨l,hl,hL⟩ := order_emb_prefix_interval s a
  obtain ⟨u,hu,hU⟩ := order_emb_prefix_interval s b
  have hlu : l≤u := by
    by_contra! H
    have q : u<s.card := lt_of_lt_of_le H hl
    let i : Fin s.card := ⟨u,q⟩
    have A := (hL i).mpr H
    have B := (hU i).mp (A.trans hAB)
    exact lt_irrefl u B
  let F := (Finset.range (u-l)).filter (fun i : ℕ=>(l+i)%J=r)
  have eqStrip : (prattLiteralProgressionStripeRadius s a b J r).card=F.card := by
    symm
    apply Finset.card_bij (fun i hi=> (⟨l+i,by
      have e := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      omega⟩ : Fin s.card))
    · intro i hi
      obtain ⟨hI,hR⟩ := Finset.mem_filter.mp hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_,?_,hR⟩
      · apply lt_of_not_ge
        intro H
        have e := (hL _).mp H
        change l+i<l at e
        omega
      · apply (hU _).mpr
        change l+i<u
        have e := Finset.mem_range.mp hI
        omega
    · intro i hi k hk e
      have e' := congrArg Fin.val e
      change l+i=l+k at e'
      omega
    · intro i hi
      obtain ⟨_,hJ1,hJ2,hiR⟩ := Finset.mem_filter.mp hi
      have I1 : l ≤ i.val := by
        apply le_of_not_gt
        intro h
        exact (not_le_of_gt hJ1) ((hL _).mpr h)
      have I2 := (hU i).mp hJ2
      have e : l+(i.val-l)=i.val := Nat.add_sub_of_le I1
      refine ⟨i.val-l,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simpa only [e] using hiR⟩,?_⟩
      exact Fin.ext e
  have eqCard : (s.filter (fun p=>a<p ∧ p≤b)).card=u-l := by
    rw [←Finset.card_range (n:=u-l)]
    symm
    apply Finset.card_bij (fun i hi=>s.orderEmbOfFin rfl (⟨l+i,by
      have e:=Finset.mem_range.mp hi
      omega⟩ : Fin s.card))
    · intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨s.orderEmbOfFin_mem rfl _,?_,?_⟩
      · apply lt_of_not_ge
        intro H
        have e := (hL _).mp H
        change l+i<l at e
        omega
      · apply (hU _).mpr
        change l+i<u
        have e := Finset.mem_range.mp hi
        omega
    · intro i hi k hk e
      have e' := congrArg Fin.val ((s.orderEmbOfFin rfl).injective e)
      change l+i=l+k at e'
      omega
    · intro p hp
      obtain ⟨hs,h1,h2⟩ := Finset.mem_filter.mp hp
      let i := (s.orderIsoOfFin rfl).symm ⟨p,hs⟩
      have hE : s.orderEmbOfFin rfl i=p := by
        rw [←Finset.coe_orderIsoOfFin_apply]
        exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨p,hs⟩)
      have J1 : l ≤ i.val := by
        by_contra! K
        have H := (hL i).mpr K
        rw [hE] at H
        omega
      have J2 : i.val<u := (hU i).mp (hE.symm ▸ h2)
      have e : l+(i.val-l)=i.val := Nat.add_sub_of_le J1
      refine ⟨i.val-l,Finset.mem_range.mpr (by omega),?_⟩
      exact (congrArg (s.orderEmbOfFin rfl) (Fin.ext e)).trans hE
  letI : NeZero J := ⟨hJ.ne'⟩
  have E : F=((Finset.range (u-l)).filter (fun i : ℕ=>((l+i:ℕ):ZMod J)∈({(r:ZMod J)}:Finset (ZMod J)))) := by
    ext i
    simp only [F,Finset.mem_filter,Finset.mem_singleton,ZMod.eq_iff_modEq_nat,Nat.ModEq,Nat.mod_eq_of_lt hr]
  change |((prattLiteralProgressionStripeRadius s a b J r).card:ℝ)-
      ((s.filter (fun p=>a<p ∧ p≤b)).card:ℝ)/(J:ℝ)|≤1
  rw [eqStrip,eqCard,E]
  simpa only [Finset.card_singleton,Nat.cast_one,mul_one] using
    residue_set_interval_endpoint_bound J l (u-l) ({(r:ZMod J)}:Finset (ZMod J))

#print axioms pratt_literal_progression_stripe_discrepancy
end
end Pratt
