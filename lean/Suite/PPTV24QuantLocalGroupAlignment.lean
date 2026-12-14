import Suite.PPTV15DiagEnergy
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
local notation "V" => D→ℂ

def slotEvaluation (z : V) (w : V) : ℂ := star z ⬝ᵥ w

theorem slotEvaluation_sum {K : Type} [Fintype K] (z : V) (w : K→V) :
    slotEvaluation z (∑ a,w a) = ∑ a,slotEvaluation z (w a) := by
  simp only [slotEvaluation,dotProduct,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

theorem slotEvaluation_sub (z z' w : V) :
    slotEvaluation z w-slotEvaluation z' w=slotEvaluation (z-z') w := by
  simp [slotEvaluation,dotProduct,Finset.sum_sub_distrib,sub_mul]

theorem slotEvaluation_sub_vec (z x y : V) :
    slotEvaluation z (x-y)=slotEvaluation z x-slotEvaluation z y := by
  exact dotProduct_sub _ _ _

def localSlotGroupSwitch (z : I→J→V) (w : I→J→V) (r : I→V) (s : J→V) (i0 : I) (j0 : J) : ℝ :=
  (∑ i,∑ j, ‖slotEvaluation (z i j-z i j0) (w i j)‖^2) +
  (∑ i,∑ j, ‖slotEvaluation (z i j-z i0 j) (w i j)‖^2) +
  (∑ i, ‖slotEvaluation (z i j0) (r i)‖^2) +
  (∑ j, ‖slotEvaluation (z i0 j) (s j)‖^2)

theorem slot_pythagorean_bound {K : Type} [Fintype K] (f : K→ℂ) (i : K)
    (B : ℝ) (hB : 0≤B) (h : ∑ j,‖f j‖^2 ≤ B^2) :
    ‖f i‖≤B := by
  classical
  have e := Finset.single_le_sum (f := fun j=>‖f j‖^2) (fun b _=>sq_nonneg _) (Finset.mem_univ i)
  exact (sq_le_sq₀ (norm_nonneg _) hB).mp (e.trans h)

theorem slot_norm_sum_cap {K : Type} [Fintype K] (f : K→ℂ) (s : ℝ) (h : ∀ i,‖f i‖≤s) :
    ‖∑ i,f i‖≤(Fintype.card K:ℝ)*s :=
  (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (fun i _=>h i))

theorem localSlot_group_alignment (z : I→J→V) (w : I→J→V)
    (v r : I→V) (t s : J→V) (i0 : I) (j0 : J)
    (hv : ∀ i,∑ j,w i j=v i-r i)
    (ht : ∀ j,∑ i,w i j=t j-s j)
    (B : ℝ) (hB : 0≤B) (ec : localSlotGroupSwitch z w r s i0 j0 ≤ B^2) :
    ‖(∑ i,slotEvaluation (z i j0) (v i))-
      (∑ j,slotEvaluation (z i0 j) (t j))‖ ≤
      ((2:ℝ)*Fintype.card I*Fintype.card J+Fintype.card I+Fintype.card J)*B := by
  let A (i : I) (j : J) := slotEvaluation (z i j) (w i j)
  let L (i : I) (j : J) := slotEvaluation (z i j0) (w i j)
  let R (i : I) (j : J) := slotEvaluation (z i0 j) (w i j)
  let E (i : I) := slotEvaluation (z i j0) (r i)
  let F (j : J) := slotEvaluation (z i0 j) (s j)
  have non (a : I→J→ℂ) : 0≤∑ i,∑ j,‖a i j‖^2 :=
    Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  have ne (e : I→ℂ) : 0≤∑ i,‖e i‖^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have nf (f : J→ℂ) : 0≤∑ j,‖f j‖^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have ec' : (∑ i,∑ j,‖A i j-L i j‖^2)+(∑ i,∑ j,‖A i j-R i j‖^2)+
      (∑ i,‖E i‖^2)+(∑ j,‖F j‖^2)≤B^2 := by
    simpa only [A,L,R,E,F,slotEvaluation_sub,localSlotGroupSwitch] using ec
  have hL (i : I) (j : J) : ‖A i j-L i j‖≤B := by
    apply slot_pythagorean_bound (fun p : I×J=>A p.1 p.2-L p.1 p.2) (i,j) B hB
    rw [Fintype.sum_prod_type]
    linarith only [ec',non (fun i j=>A i j-R i j),ne E,nf F]
  have hR (i : I) (j : J) : ‖A i j-R i j‖≤B := by
    apply slot_pythagorean_bound (fun p : I×J=>A p.1 p.2-R p.1 p.2) (i,j) B hB
    rw [Fintype.sum_prod_type]
    linarith only [ec',non (fun i j=>A i j-L i j),ne E,nf F]
  have hE (i : I) : ‖E i‖≤B := by
    apply slot_pythagorean_bound E i B hB
    linarith only [ec',non (fun i j=>A i j-L i j),non (fun i j=>A i j-R i j),nf F]
  have hF (j : J) : ‖F j‖≤B := by
    apply slot_pythagorean_bound F j B hB
    linarith only [ec',non (fun i j=>A i j-L i j),non (fun i j=>A i j-R i j),ne E]
  have exactL : (∑ i,slotEvaluation (z i j0) (v i))=(∑ i,∑ j,L i j)+(∑ i,E i) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [L,E]
    rw [←slotEvaluation_sum,hv,slotEvaluation_sub_vec,sub_add_cancel]
  have exactR : (∑ j,slotEvaluation (z i0 j) (t j))=(∑ i,∑ j,R i j)+(∑ j,F j) := by
    rw [Finset.sum_comm,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [R,F]
    rw [←slotEvaluation_sum,ht,slotEvaluation_sub_vec,sub_add_cancel]
  have abL := slot_norm_sum_cap (fun p : I×J=> A p.1 p.2-L p.1 p.2) B (fun p=>hL p.1 p.2)
  have abR := slot_norm_sum_cap (fun p : I×J=> A p.1 p.2-R p.1 p.2) B (fun p=>hR p.1 p.2)
  simp only [Fintype.sum_prod_type,Finset.sum_sub_distrib,Fintype.card_prod,Nat.cast_mul] at abL abR
  rw [exactL,exactR]
  let SA := ∑ i,∑ j,A i j
  let SL := ∑ i,∑ j,L i j
  let SR := ∑ i,∑ j,R i j
  change ‖(SL+∑ i,E i)-(SR+∑ j,F j)‖≤_
  have eq : (SL+∑ i,E i)-(SR+∑ j,F j) = (-(SA-SL)+(SA-SR))+((∑ i,E i)-(∑ j,F j)) := by ring
  rw [eq]
  calc
    _ ≤ (‖SA-SL‖+‖SA-SR‖)+(‖∑ i,E i‖+‖∑ j,F j‖) := by
      apply (norm_add_le _ _).trans
      apply add_le_add
      · simpa only [norm_neg] using (norm_add_le (-(SA-SL)) (SA-SR))
      · exact norm_sub_le _ _
    _ ≤ _ := by
      change ‖SA-SL‖≤_ at abL
      change ‖SA-SR‖≤_ at abR
      linarith only [abL,abR,slot_norm_sum_cap E B hE,slot_norm_sum_cap F B hF]

#print axioms localSlot_group_alignment
end
end LeanSuite.PPTSlot
