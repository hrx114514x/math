import Suite.PPTV24QuantSourceUniformModel
import Suite.PPTV24GrowingSeedProjectedInitialization
import Suite.PPTV24QuantSourceGrowthSizes
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (form marginalL)
noncomputable section
set_option maxHeartbeats 700000

theorem quant_source_constant_uniform_of_exact_tests
    {A B P : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype P]
    [Nonempty A] [Nonempty B] {cap s q : ℕ}
    (R : Matrix (A×B) (A×B) ℂ) (pR : R.PosSemidef) (ptR : quantBothPT R)
    (hA : Fintype.card A≤cap) (hB : Fintype.card B≤cap)
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (Proj : P→Fin s→Matrix B B ℂ)
    (xr : ∀ i,star (x i)=x i) (ur : ∀ p j i,star (u p j i)=u p j i)
    (ph : ∀ p j,(Proj p j).IsHermitian) (pi : ∀ p j,Proj p j*Proj p j=Proj p j)
    (mult : QuantitativeMultiplicity q s Proj)
    (ker : ∀ p j v,R*ᵥLeanSuite.GlueV10.tensorVec (u p j) (Proj p j*ᵥv)=0)
    (mass : form (marginalL R) x x=1) (tot : ∀ p,(∑ j,u p j)=x) :
    Nonempty (QuantSourceUniformModel A B P cap 1 s q 1) := by
  have hP : RealPPTLink R := quant_real_ppt_link_of_psd_both_pt pR ptR
  have hchain : BoundedRealPPTChain cap 1 A B R := BoundedRealPPTChain.one hP hA hB
  have tr0 : 0≤R.trace.re := (Complex.nonneg_iff.mp (trace_psd_complex_nonneg R pR)).1
  refine ⟨{ R := fun _=>R
            anchor := x
            u := u
            Proj := Proj
            delta := 1
            traceConstant := R.trace.re
            errorConstant := 0
            delta_pos := zero_lt_one
            trace_nonneg := tr0
            error_nonneg := le_rfl
            anchor_real := xr
            u_real := ur
            proj_hermitian := ph
            proj_idempotent := pi
            multiplicity := mult
            chain := fun _ _ _=>hchain
            ker := fun _ _ _=>ker
            trace := ?_
            anchor_norm := fun _ _ _=>mass
            defect := ?_ }⟩
  · intro t ht t1
    have H : 1≤((t^(1:ℕ))⁻¹)^6 := one_le_pow₀ ((one_le_inv₀ (pow_pos ht _)).mpr (pow_le_one₀ ht.le t1))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left H tr0
  · intro _ _ _ p
    simp [quantTestDefect,tot p,form]

#print axioms quant_source_constant_uniform_of_exact_tests

theorem quant_source_projected_initial_uniform (q cap : ℕ) (hcap : 2*q+3≤cap) :
    Nonempty (QuantSourceUniformModel (Fin 3) (Fin (2*q+3)) (Fin 3↪Sym2 (Fin (2*q+3))) cap 1 3 q 1) := by
  letI : Nonempty (Fin (2*q+3)) := ⟨⟨0,by omega⟩⟩
  have init := seed_source_projected_initial_test_data q
  unfold seedProjectedInitialTestData at init
  dsimp only at init
  obtain ⟨r,h,_,pR,wR,lR,aR,u,Proj,mult,proj,dat⟩ := init
  have ca : Fintype.card (Fin 3)≤cap := by rw [Fintype.card_fin]; omega
  have cb : Fintype.card (Fin (2*q+3))≤cap := by simpa using hcap
  exact quant_source_constant_uniform_of_exact_tests (A:=Fin 3) (B:=Fin (2*q+3))
    (P:=Fin 3↪Sym2 (Fin (2*q+3))) _ pR ⟨lR,wR⟩ ca cb seedCanonicalAnchor u Proj
    (by intro i; simp [seedCanonicalAnchor,Pi.single_apply])
    (fun p j i=>congrFun ((dat p).1 j) i) (fun p j=>(proj p j).1) (fun p j=>(proj p j).2.1)
    mult (fun p j v=>(dat p).2.2 j v) aR (fun p=>(dat p).2.1)

#print axioms quant_source_projected_initial_uniform
end
end LeanSuite.PPTSlot

