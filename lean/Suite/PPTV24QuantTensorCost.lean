import Suite.PPTV15TensorExpect
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (form)
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
local notation "M" => Matrix A A ℂ

theorem quant_tensor_form_real_prod (W : M) (p : W.PosSemidef) (v : I→A→ℂ) :
    (form (tensorProductMatrix (fun _ : I=>W)) (tensorProductVec v) (tensorProductVec v)).re =
      ∏ i,(form W (v i) (v i)).re := by
  rw [tensorProductMatrix_form]
  have e (i : I) : form W (v i) (v i)=((form W (v i) (v i)).re:ℂ) := by
    have hi := (Complex.nonneg_iff.mp (p.2 (v i))).2
    apply Complex.ext
    · simp
    · simpa using hi.symm
  have eq : (∏ i,form W (v i) (v i))=∏ i,((form W (v i) (v i)).re:ℂ) :=
    Finset.prod_congr rfl (fun i _=>e i)
  rw [eq,←Complex.ofReal_prod,Complex.ofReal_re]

theorem quantCost_ordinary_and_defect (W : M) (p : W.PosSemidef) (v : I→A→ℂ)
    (bad defect : Finset I) (dis : Disjoint bad defect)
    (s u : ℝ) (s0 : 0≤s) (u0 : 0≤u)
    (hb : ∀ i∈bad,(form W (v i) (v i)).re≤u)
    (hd : ∀ i∈defect,(form W (v i) (v i)).re≤s)
    (hn : ∀ i, i∉bad → i∉defect → (form W (v i) (v i)).re≤1) :
    (form (tensorProductMatrix (fun _ : I=>W)) (tensorProductVec v) (tensorProductVec v)).re
      ≤ u^bad.card*s^defect.card := by
  rw [quant_tensor_form_real_prod W p v]
  let f (i : I) := if i∈bad then u else 1
  let g (i : I) := if i∈defect then s else 1
  calc
    _ ≤ ∏ i,f i*g i := by
      apply Finset.prod_le_prod (fun i _=>(Complex.nonneg_iff.mp (p.2 (v i))).1)
      intro i _
      by_cases ib : i∈bad
      · have id : i∉defect := fun id=>Finset.disjoint_left.mp dis ib id
        simpa only [f,g,if_pos ib,if_neg id,mul_one] using hb i ib
      · by_cases id : i∈defect
        · simpa only [f,g,if_neg ib,if_pos id,one_mul] using hd i id
        · simpa only [f,g,if_neg ib,if_neg id,mul_one] using hn i ib id
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      unfold f g
      simp only [←Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const]

theorem quantCost_two_arbitrary_slots (W : M) (p : W.PosSemidef) (v : I→A→ℂ)
    (bad defect : Finset I) (dis : Disjoint bad defect) (b2 : bad.card≤2)
    (s : ℝ) (s0 : 0<s) (s1 : s≤1)
    (hb : ∀ i∈bad,(form W (v i) (v i)).re≤(s⁻¹)^6)
    (hd : ∀ i∈defect,(form W (v i) (v i)).re≤s)
    (hn : ∀ i, i∉bad → i∉defect → (form W (v i) (v i)).re≤1) :
    (form (tensorProductMatrix (fun _ : I=>W)) (tensorProductVec v) (tensorProductVec v)).re ≤ (s⁻¹)^12 := by
  have ub : 1≤(s⁻¹)^6 := one_le_pow₀ (one_le_inv₀ s0 |>.2 s1)
  calc
    _ ≤ ((s⁻¹)^6)^bad.card*s^defect.card :=
      quantCost_ordinary_and_defect W p v bad defect dis s _ s0.le (by positivity) hb hd hn
    _ ≤ ((s⁻¹)^6)^2*1 := mul_le_mul (pow_le_pow_right₀ ub b2) (pow_le_one₀ s0.le s1)
      (by positivity) (by positivity)
    _ = _ := by rw [mul_one,←pow_mul]

theorem quantCost_one_arbitrary_32_defects (W : M) (p : W.PosSemidef) (v : I→A→ℂ)
    (bad defect : Finset I) (dis : Disjoint bad defect) (b1 : bad.card≤1) (d32 : 32≤defect.card)
    (s : ℝ) (s0 : 0<s) (s1 : s≤1)
    (hb : ∀ i∈bad,(form W (v i) (v i)).re≤(s⁻¹)^6)
    (hd : ∀ i∈defect,(form W (v i) (v i)).re≤s)
    (hn : ∀ i, i∉bad → i∉defect → (form W (v i) (v i)).re≤1) :
    (form (tensorProductMatrix (fun _ : I=>W)) (tensorProductVec v) (tensorProductVec v)).re ≤ s^26 := by
  have ub : 1≤(s⁻¹)^6 := one_le_pow₀ (one_le_inv₀ s0 |>.2 s1)
  calc
    _ ≤ ((s⁻¹)^6)^bad.card*s^defect.card :=
      quantCost_ordinary_and_defect W p v bad defect dis s _ s0.le (by positivity) hb hd hn
    _ ≤ ((s⁻¹)^6)^1*s^32 := mul_le_mul (pow_le_pow_right₀ ub b1)
      (pow_le_pow_of_le_one s0.le s1 d32) (by positivity) (by positivity)
    _ = _ := by
      rw [pow_one,show (32:ℕ)=6+26 by norm_num,pow_add,←mul_assoc,←mul_pow,
        inv_mul_cancel₀ s0.ne',one_pow,one_mul]

#print axioms quantCost_two_arbitrary_slots
#print axioms quantCost_one_arbitrary_32_defects
end
end LeanSuite.PPTSlot
