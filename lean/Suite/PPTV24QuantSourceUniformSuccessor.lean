import Suite.PPTV24QuantSourceUniformModel
import Suite.PPTV24QuantSourceSmallCutoff
import Suite.PPTV24QuantSourceMassExponent
import Suite.PPTV24QuantSourceTraceExponent
import Suite.PPTV24QuantSourceNextVectors
import Suite.PPTV24QuantNormalizePPTState
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (form marginalL)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {A B P : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Nonempty A] [Nonempty B] [Nonempty P]
variable {cap cap' n s q q' a : ℕ}
local notation "I" => QuantSlot 32
local notation "X" => QuantTestAssignment P 32
local notation "L" => QuantNewLabel P 32 s
local notation "Y" => (I→B)
local notation "M'" => Matrix (L×Y) (L×Y) ℂ
local notation "s'" => (12*32^2*s^2)

theorem quant_source_next_vectors_as_single [DecidableEq L] (p : X) (j : Fin s') :
    quantSourceNextVectors p j=Pi.single (p,(quantOrderedPairEquivFin 32 s).symm j) (1:ℂ) := by
  funext l
  simp only [quantSourceNextVectors,quantSourceBasis,Pi.single_apply]
  split_ifs <;> simp_all

theorem quant_source_uniform_successor
    (S : QuantSourceUniformModel A B P cap n s q a) (a1 : 1≤a) (s0 : 0<s)
    (capacity : (1+128*s)*q'≤q) (hpow : cap^128≤cap') (hlabel : Fintype.card L≤cap') :
    Nonempty (QuantSourceUniformModel L Y X cap' (n+1) s' q' (6*a)) := by
  classical
  have cards : Fintype.card I=128 := by
    change Fintype.card (Fin 4×Fin 32)=128
    simp only [Fintype.card_prod,Fintype.card_fin] <;> decide
  let o : X→ℕ := fun p=>(Fintype.equivFin X p).val
  have oi : Function.Injective o := fun _ _ h=>(Fintype.equivFin X).injective (Fin.ext h)
  obtain ⟨c,hc⟩ := exists_nat_gt (quantSourceSOSConstant P 32 s^2)
  let cR : ℝ := c
  have c0 : 0≤cR := Nat.cast_nonneg _
  have clarge : quantSourceSOSConstant P 32 s^2≤4*cR := by
    change quantSourceSOSConstant P 32 s^2≤4*(c:ℝ)
    exact hc.le.trans (by nlinarith only [c0])
  let T := 2*quantSourceTraceBoundConstant P 32 s cR S.occurrenceConstant
  let H := quantSourceMassConstant P s cR S.occurrenceConstant S.errorConstant
  have C0 : 0≤quantSourceTraceBoundConstant P 32 s cR S.occurrenceConstant := by
    unfold quantSourceTraceBoundConstant
    positivity
  have T0 : 0≤T := mul_nonneg (by norm_num) C0
  have H0 : 0≤H := by
    unfold H quantSourceMassConstant
    have := S.error_nonneg
    have := zero_le_one.trans (quant_source_occurrence_constant_ge_one S)
    positivity
  obtain ⟨δ,δp,cut⟩ := quant_source_scalar_small_cutoff a a1 S.errorConstant H S.delta
    S.error_nonneg H0 S.delta_pos
  let p₀ : X := Classical.choice inferInstance
  let x' : L→ℂ := quantSourceTestMask p₀
  let u' : X→Fin s'→L→ℂ := quantSourceNextVectors
  let V' := quantSourceNextTests (k:=32) S.Proj
  have cQ : (1+4*32*s)*q'≤q := capacity
  have pProj (p : X) (j : Fin s') :
      (V' p j).IsHermitian ∧ V' p j*V' p j=V' p j :=
    quant_source_next_proj_hermitian_idempotent S.Proj S.proj_hermitian S.proj_idempotent p _
  have mProj := quant_source_next_test_multiplicity (k:=32) q q' S.Proj S.multiplicity cQ
  letI : Nonempty L := Fintype.card_pos_iff.mp (by
    rw [quant_new_labels_card]
    have : 0<Fintype.card P := Fintype.card_pos
    positivity)
  have each (t : ℝ) (ht : 0<t) (hδ : t≤δ) : ∃ Z : M',
      BoundedRealPPTChain cap' (n+1) L Y Z ∧
      (∀ p j v,Z*ᵥLeanSuite.GlueV10.tensorVec (u' p j) (V' p j*ᵥv)=0) ∧
      Z.trace.re≤T*((t^(6*a))⁻¹)^6 ∧
      form (marginalL Z) x' x'=1 ∧
      (∀ p,(form (marginalL Z) (quantTestDefect x' u' p) (quantTestDefect x' u' p)).re≤(8*H)*t^(6*a)) := by
    obtain ⟨td,t1,e1,es,half⟩ := cut t ht hδ
    let R := S.R t
    let Z := quantSourceNextOperator S.anchor S.u o a t cR R
    have hcR := S.chain t ht td
    have hR := quant_real_ppt_chain_link (quant_bounded_chain_forget hcR)
    have hrp : quantBothPT R := ⟨hR.2.2.1,hR.2.1⟩
    have hJ := quant_source_completion_pos_and_bothPT S.anchor S.u o oi S.anchor_real S.u_real a t cR ht c0 clarge
    have hten : BoundedRealPPTChain (cap^128) n (I→A) Y (partyTensorPower (fun _ : I=>R)) := by
      have ht0 : BoundedRealPPTChain (cap^(Fintype.card I)) n (I→A) Y
          (partyTensorPower (fun _ : I=>R)) := quant_bounded_chain_tensor hcR
      simpa only [cards] using ht0
    have zchain : BoundedRealPPTChain cap' (n+1) L Y Z := BoundedRealPPTChain.cons
      (quant_real_ppt_link_of_psd_both_pt hJ.1 hJ.2) (quant_bounded_chain_mono hten hpow) hlabel
    obtain ⟨pZ,ptZ,_,kerZ,_⟩ := quant_source_actual_next_operator S.anchor S.u o oi
      S.anchor_real S.u_real a t cR ht c0 clarge R hR.1 hrp S.Proj
      S.proj_hermitian S.proj_idempotent (S.ker t ht td) q q' S.multiplicity cQ
    have rad : 0≤H*t^(6*a) := mul_nonneg H0 (pow_nonneg ht.le _)
    have formb (p q : X) :
        |(form (marginalL Z) (quantSourceTestMask p) (quantSourceTestMask q)).re-1|≤H*t^(6*a) := by
      have m := quant_source_next_test_mass_exponent6 R hR.1 S.anchor S.u S.anchor_real S.u_real
        (S.anchor_norm t ht td) o oi a t cR S.occurrenceConstant S.errorConstant ht t1 c0
        (quant_source_occurrence_constant_ge_one S) S.error_nonneg e1 es (S.defect t ht td)
        (quant_source_uniform_occurrence_energy S t ht td) p q
      exact (by simpa only [Complex.sub_re,Complex.one_re] using (Complex.abs_re_le_norm _).trans m)
    obtain ⟨r,rp,_,_,_,_,normZ,defZ,traceZ,kernorm⟩ := quantitative_normalize_actual_ppt_state Z pZ ptZ.1 ptZ.2
      (quantSourceTestMask (s:=s)) (H*t^(6*a)) rad half formb p₀
    let U := ((r:ℝ):ℂ)•Z
    have hpU := LeanSuite.GlueV10.real_smul_psd r rp.le pZ
    refine ⟨U,quant_bounded_chain_nonneg_smul zchain r rp.le,?_,?_,?_,?_⟩
    · intro p j v
      apply (kernorm _).2
      change Z*ᵥLeanSuite.GlueV10.tensorVec (quantSourceNextVectors p j)
        (quantSourceNextProj S.Proj p ((quantOrderedPairEquivFin 32 s).symm j)*ᵥv)=0
      rw [quant_source_next_vectors_as_single]
      exact kerZ (p,(quantOrderedPairEquivFin 32 s).symm j) v
    · have tr := quant_source_next_trace_exponent30 S.anchor S.u S.anchor_real S.u_real o R hR.1 a t cR
        S.occurrenceConstant (S.errorConstant*t^a) ht t1 c0 (quant_source_occurrence_constant_ge_one S)
        (mul_nonneg S.error_nonneg (pow_nonneg ht.le _)) e1
        (by rw [S.anchor_norm t ht td]; simp) (S.defect t ht td)
        (quant_source_uniform_occurrence_energy S t ht td)
      have inv1 : 1≤(t^a)⁻¹ := (one_le_inv₀ (pow_pos ht _)).mpr (pow_le_one₀ ht.le t1)
      have pw : t^(6*a)=(t^a)^6 := by rw [Nat.mul_comm 6 a,pow_mul]
      have powcmp : ((t^a)⁻¹)^30≤((t^(6*a))⁻¹)^6 := by
        rw [pw,←inv_pow (t^a) 6,←pow_mul]
        exact pow_le_pow_right₀ inv1 (show (30:ℕ)≤36 by decide)
      calc
        _ ≤ 2*Z.trace.re := traceZ
        _ ≤ 2*(quantSourceTraceBoundConstant P 32 s cR S.occurrenceConstant*((t^a)⁻¹)^30) :=
          mul_le_mul_of_nonneg_left tr (by norm_num)
        _ = T*((t^a)⁻¹)^30 := by simp only [T,mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left powcmp T0
    · apply Complex.ext
      · exact normZ
      · change (form (marginalL U) x' x').im=0
        exact (Complex.nonneg_iff.mp ((LeanSuite.GlueV10.marginalL_psd hpU).2 x')).2.symm
    · intro p
      have d : quantTestDefect x' u' p=x'-quantSourceTestMask p := by
        unfold quantTestDefect
        rw [show (∑ j,u' p j)=quantSourceTestMask p from quant_source_next_test_sum p]
      rw [d]
      exact (defZ p).trans_eq (by ring)
  let R' (t : ℝ) : M' := if e : 0<t ∧ t≤δ then (each t e.1 e.2).choose else 0
  have spec (t : ℝ) (ht : 0<t) (hh : t≤δ) := (each t ht hh).choose_spec
  have eR (t : ℝ) (ht : 0<t) (hh : t≤δ) : R' t=(each t ht hh).choose := by
    have h : 0<t ∧ t≤δ := ⟨ht,hh⟩
    simp only [R',dif_pos h]
  refine ⟨⟨R',x',u',V',δ,T,8*H,δp,T0,mul_nonneg (by norm_num) H0,
    quant_source_test_mask_reality p₀,quant_source_next_vector_reality,fun p j=>(pProj p j).1,
    fun p j=>(pProj p j).2,mProj,?_,?_,?_,?_,?_⟩⟩
  · intro t ht hh
    rw [eR t ht hh]
    exact (spec t ht hh).1
  · intro t ht hh
    rw [eR t ht hh]
    exact (spec t ht hh).2.1
  · intro t ht hh
    rw [eR t ht hh]
    exact (spec t ht hh).2.2.1
  · intro t ht hh
    rw [eR t ht hh]
    exact (spec t ht hh).2.2.2.1
  · intro t ht hh
    rw [eR t ht hh]
    exact (spec t ht hh).2.2.2.2


set_option maxRecDepth 3500 in
#print axioms quant_source_uniform_successor
end
end LeanSuite.PPTSlot

