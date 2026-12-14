import Suite.PPTV24QuantSourceLFactorMass
import Suite.PPTV24QuantSourceFullDefectCost
import Suite.PPTV15TensorMarginal
import Suite.PPTV24QuantSourceRealWords
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (form marginalL)
noncomputable section
set_option maxHeartbeats 2800000
variable {A B P : Type} {s : ℕ} [Fintype A] [Fintype B] [Fintype P]
local notation "X" => QuantTestAssignment P 32
local notation "L" => QuantNewLabel P 32 s
local notation "I" => QuantSlot 32
local notation "D" => (I→A)
local notation "Y" => (I→B)
local notation "O" => Fin 32×Fin s

theorem quant_source_sym_form_near_one (R : Matrix (D×Y) (D×Y) ℂ)
    (p : (marginalL R).PosSemidef) (a h k : D→ℂ) (an : form (marginalL R) a a=1)
    (realA : star (a-h)=a-h) (realB : star (a-k)=a-k)
    (e : ℝ) (e0 : 0≤e) (e1 : e≤1)
    (hn : (form (marginalL R) h h).re≤e^2) (kn : (form (marginalL R) k k).re≤e^2) :
    ‖quantSymMarginalForm R (a-h) (a-k)-1‖≤3*e := by
  classical
  have ab := quantitative_pair_form_near_one _ p a h k an e e0 e1 hn kn
  have ba := quantitative_pair_form_near_one _ p a k h an e e0 e1 kn hn
  rw [quantSymMarginalForm,realA,realB,show
    (form (marginalL R) (a-h) (a-k)+form (marginalL R) (a-k) (a-h))/2-1=
    ((form (marginalL R) (a-h) (a-k)-1)+(form (marginalL R) (a-k) (a-h)-1))/2 by ring]
  rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  exact (norm_add_le _ _).trans (by linarith only [ab,ba])

theorem quant_source_L_actual_test_mass_near_one
    (R : Matrix (A×B) (A×B) ℂ) (rPSD : R.PosSemidef)
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (xr : ∀ i,star (x i)=x i) (ur : ∀ p j i,star (u p j i)=u p j i)
    (an : form (marginalL R) x x=1)
    (e : ℝ) (e0 : 0≤e) (e1 : e≤1) (es : 3*e^16≤1)
    (err : ∀ p,(form (marginalL R) (quantTestDefect x u p) (quantTestDefect x u p)).re≤e)
    (ord : X→ℕ) (oi : Function.Injective ord) (p q : X) :
    ‖quantSourceTestMass (partyTensorPower (fun _ : I=>R)) (quantSourceL x u ord)
        (quantSourceTestMask p) (quantSourceTestMask q)-1‖≤9*e^16 := by
  classical
  let W := marginalL R
  let T := partyTensorPower (fun _ : I=>R)
  let a := quantSourceAnchorTensor (k:=32) x
  let def₁ (p : X) (g : QuantGroup) := tensorProductVec
    (quantReplaceGroup (fun _ : I=>x) g (quantSourceFullDefectWord x u p g))
  let def₂ (p q : X) (g h : QuantGroup) := tensorProductVec
    (quantReplaceGroup (quantReplaceGroup (fun _ : I=>x) h (quantSourceFullDefectWord x u q h))
      g (quantSourceFullDefectWord x u p g))
  have wP := LeanSuite.GlueV10.marginalL_psd rPSD
  have tP : (marginalL T).PosSemidef :=
    LeanSuite.GlueV10.marginalL_psd (partyTensorPower_pos _ (fun _=>rPSD))
  have wt : marginalL T=tensorProductMatrix (fun _ : I=>W) := partyTensor_marginal _
  have at' : form (marginalL T) a a=1 := by
    rw [wt]
    unfold a quantSourceAnchorTensor
    rw [tensorProductMatrix_form]
    simp only [W,an,Finset.prod_const_one]
  have hd (p q : X) (g h : QuantGroup) (ne : g≠h) :
      (form (marginalL T) (def₁ p g) (def₁ p g)).re≤(e^16)^2 ∧
      (form (marginalL T) (def₁ q h) (def₁ q h)).re≤(e^16)^2 ∧
      (form (marginalL T) (def₂ p q g h) (def₂ p q g h)).re≤(e^16)^2 := by
    rw [wt,←pow_mul]
    exact quant_source_actual_full_defects_cost W wP x u e e0 e1 (by simpa [W,an]) err p q g h ne
  have S (p : X) (g : QuantGroup) :
      quantSourceGroupSumVec x u p g=a-def₁ p g := quant_source_sum_single_eq_anchor_sub_defect x u p g
  have V (p q : X) (g h : QuantGroup) (ne : g≠h) :
      quantSourcePairGroupsSumVec x u p q g h=a-(def₁ p g+def₁ q h-def₂ p q g h) :=
    quant_source_sum_double_eq_anchor_defects x u p q g h ne
  have rs (p : X) (g : QuantGroup) :
      star (quantSourceGroupSumVec x u p g)=quantSourceGroupSumVec x u p g := by
    unfold quantSourceGroupSumVec
    rw [star_sum]
    exact Finset.sum_congr rfl (fun i _=>funext (quant_source_single_vec_reality x u xr ur (p,(g,i))))
  have rv (p q : X) (g h : QuantGroup) :
      star (quantSourcePairGroupsSumVec x u p q g h)=quantSourcePairGroupsSumVec x u p q g h := by
    unfold quantSourcePairGroupsSumVec
    simp only [star_sum]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl
      (fun j _=>funext (quant_source_double_vec_reality x u xr ur (p,(g,i)) (q,(h,j)))))
  have hdiag (p : X) : ‖quantSourceDiagMassByTest T x u p-1‖≤9*e^16 := by
    rw [quant_source_diag_mass_factored,S,S]
    obtain ⟨h₀,h₁,_⟩ := hd p p 0 1 (by decide)
    have res := quant_source_sym_form_near_one T tP a (def₁ p 0) (def₁ p 1) at'
      (by rw [←S]; exact rs _ _) (by rw [←S]; exact rs _ _) (e^16) (pow_nonneg e0 _)
      (pow_le_one₀ e0 e1) h₀ h₁
    exact res.trans (by linarith only [pow_nonneg e0 16])
  have hcross (p q : X) : ‖quantSourceCrossMassByTest T x u p q-1‖≤9*e^16 := by
    rw [quant_source_cross_mass_factored,V _ _ _ _ (by decide),V _ _ _ _ (by decide)]
    obtain ⟨h₀,h₂,h₀₂⟩ := hd p q 0 2 (by decide)
    obtain ⟨h₁,h₃,h₁₃⟩ := hd p q 1 3 (by decide)
    have r₀ := quant_source_three_error_energy _ tP _ _ _ (e^16) (pow_nonneg e0 _) h₀ h₂ h₀₂
    have r₁ := quant_source_three_error_energy _ tP _ _ _ (e^16) (pow_nonneg e0 _) h₁ h₃ h₁₃
    have res := quant_source_sym_form_near_one T tP a _ _ at'
      (by rw [←V _ _ _ _ (by decide)]; exact rv _ _ _ _)
      (by rw [←V _ _ _ _ (by decide)]; exact rv _ _ _ _)
      (3*e^16) (by positivity) es r₀ r₁
    exact res.trans_eq (by ring)
  change ‖quantSourceTestMass T (quantSourceL x u ord) (quantSourceTestMask p) (quantSourceTestMask q)-1‖≤_
  rw [quant_source_L_test_mass_reindexed]
  by_cases pq : p=q
  · subst q
    simpa using hdiag p
  · have ne : ord p≠ord q := fun h=>pq (oi h)
    rcases lt_or_gt_of_ne ne with h | h
    · simpa [pq,h,(not_lt_of_ge h.le)] using hcross p q
    · simpa [pq,h,(not_lt_of_ge h.le)] using hcross q p

#print axioms quant_source_L_actual_test_mass_near_one
end
end LeanSuite.PPTSlot

