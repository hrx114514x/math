import Suite.PrattV14FrequencySelectedRefresh

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev ActualFrozenFrequency (D : ℕ) (r : ι→ℕ) (T : Finset ι)
    (d : (p : ↥D.primeFactors)→primeOccurrences r p) (base : ActualFreeFrequency D r d) :=
  {x : ActualFreeFrequency D r d // ∀ p i,
    ¬(i.val.val∈T ∧ outsidePrimeOccurrence r T p.val) → x p i=base p i}

def ActualSelectedResidue (D : ℕ) (r : ι→ℕ) (T : Finset ι)
    (a : (i : ι)→ZMod (r i)) (i : ι) :=
  {v : ZMod (r i) // ∀ p : ↥D.primeFactors, ∀ h : p.val∣r i,
    ¬outsidePrimeOccurrence r T p.val →
      ZMod.castHom h (ZMod p.val) v=ZMod.castHom h (ZMod p.val) (a i)}

/-- The actual conditioned congruence fiber is equivalent to the full
    independent Cartesian product of its selected residue classes.
    Each inverse point is produced by an actual reconstructed solution. -/
def actualSelectedFiberEquiv (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (T : Finset ι)
    (d : (p : ↥D.primeFactors)→primeOccurrences r p)
    (hd : ∀ p,outsidePrimeOccurrence r T p.val→(d p).val∉T)
    (base : ActualFreeFrequency D r d) :
    ActualFrozenFrequency D r T d base ≃
    ((i : {i : ι // i∈T})→ActualSelectedResidue D r T
      ((actualFrequencyFreeEquiv D hD r hr d).symm base).val i.val) := by
  classical
  let E := actualFrequencyFreeEquiv D hD r hr d
  let a := (E.symm base).val
  let B := fun (i : {i : ι // i∈T}) => ActualSelectedResidue D r T a i.val
  let forward (x : ActualFrozenFrequency D r T d base) (i : {i : ι // i∈T}) : B i := by
    refine ⟨(E.symm x.val).val i.val,?_⟩
    intro p h hp
    apply actualFrequencyFreeEquiv_inverse_prime_row D hD r hr d x.val base p ⟨i.val,h⟩
    funext j
    exact x.prop p j (fun H=>hp H.2)
  let extend (v : (i : {i : ι // i∈T})→B i) (i : ι) : ZMod (r i) :=
    if h : i∈T then (v ⟨i,h⟩).val else a i
  let back (v : (i : {i : ι // i∈T})→B i) : ActualFrozenFrequency D r T d base :=
    ⟨refreshSelectedFree D r T d base (extend v),fun p j H=>by simp [refreshSelectedFree,H]⟩
  refine ⟨forward,back,?_,?_⟩
  · intro x
    apply Subtype.ext
    funext p j
    by_cases H : j.val.val∈T ∧ outsidePrimeOccurrence r T p.val
    · have Hval := actualFrequencyFreeEquiv_inverse_free D hD r hr d x.val p j
      change refreshSelectedFree D r T d base (extend (forward x)) p j=x.val p j
      simp only [refreshSelectedFree,if_pos H,extend,dif_pos H.1]
      exact Hval
    · change refreshSelectedFree D r T d base (extend (forward x)) p j=x.val p j
      simp only [refreshSelectedFree,if_neg H]
      exact (x.prop p j H).symm
  · intro v
    funext i
    apply Subtype.ext
    have hv : ∀ p : ↥D.primeFactors, ∀ j : primeOccurrences r p,j.val∈T →
        ¬outsidePrimeOccurrence r T p.val →
        ZMod.castHom j.prop (ZMod p.val) (extend v j.val)=
        ZMod.castHom j.prop (ZMod p.val) ((E.symm base).val j.val) := by
      intro p j hj hp
      rw [show extend v j.val=(v ⟨j.val,hj⟩).val by simp [extend,hj]]
      exact (v ⟨j.val,hj⟩).prop p j.prop hp
    have H := refreshSelectedFree_realizes D hD r hr T d hd base (extend v) hv i.val i.prop
    change ((E.symm (refreshSelectedFree D r T d base (extend v))).val i.val)=(v i).val
    rw [H]
    simp [extend,i.prop]

def actualSelectedResidueFintype (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (T : Finset ι) (a : (i : ι)→ZMod (r i)) (i : ι) :
    Fintype (ActualSelectedResidue D r T a i) := by
  classical
  letI : NeZero (r i) := ⟨denom_ne_zero hD (hr i)⟩
  unfold ActualSelectedResidue
  infer_instance

/-- In particular, the selected residues under the exact uniform
    conditioned sum have the genuine product-average factorization. -/
theorem actualSelectedFiber_average (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (T : Finset ι)
    (d : (p : ↥D.primeFactors)→primeOccurrences r p)
    (hd : ∀ p,outsidePrimeOccurrence r T p.val→(d p).val∉T)
    (base : ActualFreeFrequency D r d)
    [∀ i : {i : ι // i∈T}, Fintype (ActualSelectedResidue D r T
      ((actualFrequencyFreeEquiv D hD r hr d).symm base).val i.val)]
    [Fintype (ActualFrozenFrequency D r T d base)]
    (F : (i : {i : ι // i∈T}) →
      ActualSelectedResidue D r T ((actualFrequencyFreeEquiv D hD r hr d).symm base).val i.val → ℝ) :
    (∑ x : ActualFrozenFrequency D r T d base,
      ∏ i,F i (actualSelectedFiberEquiv D hD r hr T d hd base x i))/
      (Fintype.card (ActualFrozenFrequency D r T d base):ℝ) =
      ∏ i, (∑ a,F i a)/(Fintype.card (ActualSelectedResidue D r T
      ((actualFrequencyFreeEquiv D hD r hr d).symm base).val i.val):ℝ) := by
  classical
  let e := actualSelectedFiberEquiv D hD r hr T d hd base
  have HS := Fintype.sum_equiv e (fun x=>∏ i,F i (e x i)) (fun v=>∏ i,F i (v i)) (fun _=>rfl)
  rw [HS,Fintype.card_congr e]
  rw [← Fintype.prod_sum,Fintype.card_pi,Nat.cast_prod,Finset.prod_div_distrib]

#print axioms actualSelectedFiberEquiv
#print axioms actualSelectedFiber_average
end
end Pratt
