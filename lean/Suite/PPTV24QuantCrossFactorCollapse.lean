import Suite.PPTV24QuantCrossGram
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I J K L E TU TB : Type}
 [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype E] [Fintype TU] [Fintype TB]
local notation "V" => E→ℂ

theorem quant_cross_factor_collapse
    (z : V) (U : TU→V) (B : TB→V) (a : I→K→V) (b : J→L→V)
    (a₀ r : I→V) (b₀ s : J→V)
    (ac : ∀ i,∑ k,a i k=a₀ i-r i) (bc : ∀ j,∑ l,b j l=b₀ j-s j)
    (u0 : ∀ i,a₀ i∈Set.range U) (u1 : ∀ j l,b j l∈Set.range U)
    (hr : ∀ i,r i∈Set.range B) (hs : ∀ j,s j∈Set.range B) :
    ‖(∑ i,∑ k,slotEvaluation z (a i k))*star (∑ j,∑ l,slotEvaluation z (b j l))-
      (∑ i,slotEvaluation z (a₀ i))*star (∑ j,slotEvaluation z (b₀ j))‖≤
      ((Fintype.card I:ℝ)*Fintype.card J*(Fintype.card L+1))*quantListedCap U z*quantListedCap B z := by
  let p := ∑ i,∑ k,slotEvaluation z (a i k)
  let q := ∑ j,∑ l,slotEvaluation z (b j l)
  let p₀ := ∑ i,slotEvaluation z (a₀ i)
  let q₀ := ∑ j,slotEvaluation z (b₀ j)
  let x := quantListedCap U z
  let y := quantListedCap B z
  have pa : p=p₀-∑ i,slotEvaluation z (r i) := by
    unfold p p₀
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←slotEvaluation_sum,ac,slotEvaluation_sub_vec]
  have qb : q=q₀-∑ j,slotEvaluation z (s j) := by
    unfold q q₀
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [←slotEvaluation_sum,bc,slotEvaluation_sub_vec]
  have x0 : 0≤x := Real.sqrt_nonneg _
  have y0 : 0≤y := Real.sqrt_nonneg _
  have p0norm : ‖p₀‖≤(Fintype.card I:ℝ)*x :=
    slot_norm_sum_cap _ _ (fun i=>quantListedCap_bound U z _ (u0 i))
  have qnorm : ‖q‖≤(Fintype.card J:ℝ)*Fintype.card L*x := by
    have e := slot_norm_sum_cap (fun p : J×L=>slotEvaluation z (b p.1 p.2)) x
      (fun p=>quantListedCap_bound U z _ (u1 p.1 p.2))
    simpa only [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,q] using e
  have pe : ‖p-p₀‖≤(Fintype.card I:ℝ)*y := by
    rw [pa,show p₀-(∑ i,slotEvaluation z (r i))-p₀=-(∑ i,slotEvaluation z (r i)) by ring,norm_neg]
    exact slot_norm_sum_cap _ _ (fun i=>quantListedCap_bound B z _ (hr i))
  have qe : ‖q-q₀‖≤(Fintype.card J:ℝ)*y := by
    rw [qb,show q₀-(∑ j,slotEvaluation z (s j))-q₀=-(∑ j,slotEvaluation z (s j)) by ring,norm_neg]
    exact slot_norm_sum_cap _ _ (fun j=>quantListedCap_bound B z _ (hs j))
  change ‖p*star q-p₀*star q₀‖≤_
  rw [show p*star q-p₀*star q₀=(p-p₀)*star q+p₀*star (q-q₀) by rw [star_sub]; ring]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_star]
  calc
    _ ≤ ((Fintype.card I:ℝ)*y)*((Fintype.card J:ℝ)*Fintype.card L*x)+
      ((Fintype.card I:ℝ)*x)*((Fintype.card J:ℝ)*y) :=
      add_le_add (mul_le_mul pe qnorm (norm_nonneg _) (by positivity))
        (mul_le_mul p0norm qe (norm_nonneg _) (by positivity))
    _ = _ := by ring

#print axioms quant_cross_factor_collapse
end
end LeanSuite.PPTSlot
