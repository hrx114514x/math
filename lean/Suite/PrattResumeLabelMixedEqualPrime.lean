import Suite.PrattResumeLabelComplexSquareCorrection
import Suite.PrattResumeLabelMixedComplexExact
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000

def prattLabelComplexAllPairsModel (N : ℕ) (F G : ℕ→ℂ) : ℂ :=
  let P := (Finset.Icc 1 N).filter Nat.Prime
  ∑ z∈(P×ˢP).filter (fun z=>z.1*z.2≤N),F z.1/(((z.1:ℝ):ℂ)-1)*
    star (G z.2/(((z.2:ℝ):ℂ)-1))

theorem pratt_label_complex_all_pairs_eq (N : ℕ) (F G : ℕ→ℂ) :
    prattLabelComplexAllPairsModel N F G-prattLabelComplexOffDiagonalModel N F G=
      ∑ q∈((Finset.Icc 1 N).filter (fun q=>q.Prime ∧ q*q≤N)),
        F q/(((q:ℝ):ℂ)-1)*star (G q/(((q:ℝ):ℂ)-1)) := by
  let P := (Finset.Icc 1 N).filter Nat.Prime
  let V := (P×ˢP).filter (fun z=>z.1*z.2≤N)
  let O := prattLabelPrimePairCut N
  let D := V.filter (fun z=>z.1=z.2)
  let w (z : ℕ×ℕ) := F z.1/(((z.1:ℝ):ℂ)-1)*star (G z.2/(((z.2:ℝ):ℂ)-1))
  have hO : O=V.filter (fun z=>z.1≠z.2) := by
    ext z
    simp only [O,V,prattLabelPrimePairCut,Finset.mem_filter]
    tauto
  have hS : (∑ z∈D,w z)+(∑ z∈O,w z)=∑ z∈V,w z := by
    rw [hO]
    exact Finset.sum_filter_add_sum_filter_not V _ w
  change (∑ z∈V,w z)-(∑ z∈O,w z)=_
  rw [←hS,add_sub_cancel_right]
  symm
  apply Finset.sum_bij (fun q _=>(q,q))
  · intro q hq
    obtain ⟨hq,hp,hM⟩:=Finset.mem_filter.mp hq
    have hP : q∈P := Finset.mem_filter.mpr ⟨hq,hp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hP,hP⟩,hM⟩,rfl⟩
  · intro q _ r _ he
    exact congrArg Prod.fst he
  · intro z hz
    obtain ⟨hD,he⟩:=Finset.mem_filter.mp hz
    obtain ⟨hP,hM⟩:=Finset.mem_filter.mp hD
    obtain ⟨hq,hr⟩:=Finset.mem_product.mp hP
    obtain ⟨hq,hp⟩:=Finset.mem_filter.mp hq
    exact ⟨z.1,Finset.mem_filter.mpr ⟨hq,hp,by rwa [he] at hM ⊢⟩,Prod.ext rfl he⟩
  · intros
    rfl

theorem pratt_label_mixed_equal_prime_bound (B : ℝ) (hB : 0<B) :
    ∃ K : ℝ,0<K ∧ ∀ (N : ℕ) (F G : ℕ→ℂ),
      (∀ q,q.Prime→‖F q‖≤B*Real.log (q:ℝ)) →
      (∀ q,q.Prime→‖G q‖≤B*Real.log (q:ℝ)) →
      ‖prattLabelComplexAllPairsModel N F G-prattLabelComplexOffDiagonalModel N F G‖≤K := by
  let w (q : ℕ) := 1/(q:ℝ)^(3/2:ℝ)
  have hS : Summable w := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have h₀ (q : ℕ) : 0≤w q := by unfold w; positivity
  refine ⟨64*B^2*(∑' q,w q)+1,add_pos_of_nonneg_of_pos
    (mul_nonneg (by positivity) (tsum_nonneg h₀)) (by norm_num),?_⟩
  intro N F G hF hG
  rw [pratt_label_complex_all_pairs_eq]
  let P := (Finset.Icc 1 N).filter (fun q=>q.Prime ∧ q*q≤N)
  refine (norm_sum_le _ _).trans ?_
  have hPt (q : ℕ) (hq : q∈P) :
      ‖F q/(((q:ℝ):ℂ)-1)*star (G q/(((q:ℝ):ℂ)-1))‖≤(64*B^2)*w q := by
    have hp := (Finset.mem_filter.mp hq).2.1
    have hq₂ : (2:ℝ)≤q := by exact_mod_cast hp.two_le
    have hq₀ : 0<(q:ℝ) := by linarith
    have hqL : 0≤Real.log (q:ℝ) := Real.log_nonneg (by linarith)
    have hNeg : ‖((q:ℝ):ℂ)-1‖=(q:ℝ)-1 := by
      rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
    have hPow : Real.log (q:ℝ)≤4*(q:ℝ)^(1/4:ℝ) := by
      have H := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq₀ (1/4:ℝ))
      rw [Real.log_rpow hq₀] at H
      linarith
    have hP : (q:ℝ)/2≤(q:ℝ)-1 := by linarith
    have h1 : ‖F q‖/((q:ℝ)-1)≤(B*(4*(q:ℝ)^(1/4:ℝ)))/((q:ℝ)/2) :=
      (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hP).trans
        (div_le_div_of_nonneg_right ((hF q hp).trans (mul_le_mul_of_nonneg_left hPow hB.le)) (by positivity))
    have h2 : ‖G q‖/((q:ℝ)-1)≤(B*(4*(q:ℝ)^(1/4:ℝ)))/((q:ℝ)/2) :=
      (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hP).trans
        (div_le_div_of_nonneg_right ((hG q hp).trans (mul_le_mul_of_nonneg_left hPow hB.le)) (by positivity))
    rw [norm_mul,norm_star,norm_div,norm_div,hNeg]
    refine (mul_le_mul h1 h2 (div_nonneg (norm_nonneg _) (by linarith)) (by positivity)).trans_eq ?_
    unfold w
    have hR : (q:ℝ)^(3/2:ℝ)*(q:ℝ)^(1/2:ℝ)=(q:ℝ)^2 := by
      rw [←Real.rpow_add hq₀,show (3/2:ℝ)+1/2=2 by norm_num,Real.rpow_two]
    have hSq : (q:ℝ)^(1/4:ℝ)*(q:ℝ)^(1/4:ℝ)=(q:ℝ)^(1/2:ℝ) := by
      rw [←Real.rpow_add hq₀]; norm_num
    field_simp [hq₀.ne',(Real.rpow_pos_of_pos hq₀ (3/2:ℝ)).ne']
    nlinarith only [congrArg (fun x : ℝ=>B^2*x) hR,
      congrArg (fun x : ℝ=>B^2*(q:ℝ)^(3/2:ℝ)*x) hSq]
  change (∑ q∈P,‖F q/(((q:ℝ):ℂ)-1)*star (G q/(((q:ℝ):ℂ)-1))‖)≤_
  refine (Finset.sum_le_sum hPt).trans ?_
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hS.sum_le_tsum P (fun q _=>h₀ q)) (by positivity)).trans
    (le_add_of_nonneg_right (by norm_num))

#print axioms pratt_label_complex_all_pairs_eq
#print axioms pratt_label_mixed_equal_prime_bound
end
end Pratt
