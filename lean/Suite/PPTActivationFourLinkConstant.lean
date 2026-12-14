import Suite.PPTActivationSinkCompletion
import Suite.PPTV22ScaledForward
import Suite.PPTV22IndexConstruction
import Suite.PPTV22LeastIndex

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 1000000
local notation "J" => PPTChoi.choi
local notation "Mat" => fun A : Type => Matrix A A ℂ

theorem ppt_sink_basis_positive {K : Type} [Fintype K] [DecidableEq K] (q : K) :
    (Matrix.stdBasisMatrix q q (1:ℂ)).PosSemidef := by
  have eq : Matrix.stdBasisMatrix q q (1:ℂ) =
      Matrix.diagonal (fun i=>if i=q then (1:ℂ) else 0) := by
    ext i j
    by_cases t : i=j
    · subst j
      by_cases I : i=q <;> simp [Matrix.stdBasisMatrix,Matrix.diagonal_apply,I,Ne.symm]
    · by_cases I : i=q <;> by_cases U : j=q <;> simp_all [Matrix.stdBasisMatrix,
        Matrix.diagonal_apply,Ne.symm]
  rw [eq]
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0:ℂ)≤(if i=q then 1 else 0)
  by_cases E : i=q <;> simp [E]

theorem ppt_sink_constant_is_separable {K : Type} [Fintype K] [DecidableEq K]
    (T : Mat K→ₗ[ℂ]Mat K) (q : K)
    (eq : ∀ Z,T Z=Z.trace • Matrix.stdBasisMatrix q q 1) :
    productSeparable (J T) := by
  have C : T=prepareMap (1:Mat K) (Matrix.stdBasisMatrix q q 1) := by
    ext Z : 1
    rw [eq]
    change _=((1:Mat K)*Z).trace • Matrix.stdBasisMatrix q q 1
    rw [one_mul]
  rw [C]
  exact actual_prepareMap_separable _ _ Matrix.PosSemidef.one (ppt_sink_basis_positive q) Matrix.transpose_one

theorem actual_constant_sink_from_raw_links {m : ℕ}
    (H : Fin (m+2)→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
    (X : ForwardChoi H)
    (links : ∀ i j,RationalPPTLink (X i j))
    (hz : ∀ i j,j.val≠i.val+1→X i j=0)
    (hnz : ∀ i j,j.val=i.val+1→X i j≠0)
    (hn : ¬productSeparable
      (J (dependentBlockPow H (fun i j=>mapFromChoi (X i j)) m 0 (Fin.last (m+1))))) :
    ∃ T : Mat (Sigma (absorbingTypes H))→ₗ[ℂ]Mat (Sigma (absorbingTypes H)),
      ((J T).PosSemidef ∧ ptWord (J T)=J T ∧ ptLabel (J T)=J T) ∧
      (∀ Z,(T Z).trace=Z.trace) ∧
      (∀ j,productSeparable (J (iterPositive T j))↔m<j) ∧
      ∃ q : Sigma (absorbingTypes H),∀ Z,iterPositive T (m+1) Z=
        Z.trace • Matrix.stdBasisMatrix q q 1 := by
  classical
  let g : ℚ := 1/4
  have scale (i j : Fin (m+2)) : ∃ c : ℝ,0<c ∧
      RationalPPTLink ((c:ℂ)•X i j) ∧
      (((c:ℂ)•X i j):Matrix _ _ ℂ).trace=if j.val=i.val+1 then (g:ℂ) else 0 := by
    by_cases E : j.val=i.val+1
    · obtain ⟨c,pc,h,ht,_,_⟩:=actual_normalized_link _ (links i j) (hnz i j E) g (by norm_num [g])
      exact ⟨c,pc,h,by simpa only [if_pos E] using ht⟩
    · refine ⟨1,one_pos,?_⟩
      simp only [Complex.ofReal_one,one_smul,hz i j E,if_neg E,Matrix.trace_zero]
      exact ⟨hz i j E ▸ links i j,trivial⟩
  choose c cp cppt ct using scale
  let Y : ForwardChoi H := fun i j=>(c i j:ℂ)•X i j
  have zero (i j : Fin (m+2)) (h : j.val≠i.val+1) : Y i j=0 := by simp [Y,hz i j h]
  have zero_map (i j : Fin (m+2)) (d : i.val+1<j.val) : mapFromChoi (X i j)=0 := by
    apply choi_injective_actual
    rw [choi_mapFromChoi,hz i j (by omega),choi_linear_zero]
  obtain ⟨b,bp,B⟩:=positively_scaled_forward_power H (fun i j=>mapFromChoi (X i j))
    zero_map c cp m 0 (Fin.last (m+1)) (by simp)
  have Z : (fun i j=>mapFromChoi (Y i j))=fun i j=>(c i j:ℂ)•mapFromChoi (X i j) := by
    funext i j
    exact mapFromChoi_smul_actual _ _
  have yn : ¬productSeparable
      (J (dependentBlockPow H (fun i j=>mapFromChoi (Y i j)) m 0 (Fin.last (m+1)))) := by
    rw [Z,B,choi_smul_linear,productSeparable_positive_scale_iff _ b bp]
    exact hn
  obtain ⟨P,Tr,No,Reset⟩:=absorbing_completion_actual H Y g (by norm_num [g]) cppt ct zero yn
  let T := assembledBlockLinearMap (absorbingTypes H) (absorbingCompletion H Y)
  let q : Sigma (absorbingTypes H) := ⟨none,()⟩
  have Yes : productSeparable (J (iterPositive T (m+1))) :=
    ppt_sink_constant_is_separable _ q Reset
  exact ⟨T,P,Tr,eb_power_exact_threshold T P.1 m No Yes,q,Reset⟩

/-- A stronger existence form, using forward companion chains of any
prescribed length. The first entanglement-breaking power is exactly
m+2, and itself resets to one fixed pure state. -/
theorem ppt_exact_index_with_constant_power (m : ℕ) :
    ∃ K : Type,∃ f : Fintype K,∃ d : DecidableEq K,∃ T : Mat K→ₗ[ℂ]Mat K,
      ((J T).PosSemidef ∧ ptWord (J T)=J T ∧ ptLabel (J T)=J T) ∧
      (∀ Z,(T Z).trace=Z.trace) ∧
      (∀ j : ℕ,0<j→(productSeparable (J (mapPower0 T j))↔m+2≤j)) ∧
      ∃ q : K,∀ Z,mapPower0 T (m+2) Z=Z.trace•Matrix.stdBasisMatrix q q 1 := by
  obtain ⟨A,B,fA,fB,dA,dB,X,hX,hn⟩:=arbitrarily_long_rational_PPT_composition m
  letI := fA
  letI := fB
  letI := dA
  letI := dB
  obtain ⟨S⟩:=nonseparable_chain_indexed hX hn
  let H := S.H
  letI := S.instF
  letI := S.instD
  let Ch : ForwardChoi H := fun i j=>J (S.F i j)
  have zeroCh (i j : Fin (m+2)) (h : j.val≠i.val+1) : Ch i j=0 := by
    dsimp [Ch]
    rw [S.support i j h,choi_linear_zero]
  have mapEq : (fun i j=>mapFromChoi (Ch i j))=S.F := by
    funext i j
    apply choi_injective_actual
    rw [choi_mapFromChoi]
  have nsep : ¬productSeparable
      (J (dependentBlockPow H (fun i j=>mapFromChoi (Ch i j)) m 0 (Fin.last (m+1)))) := by
    have P := S.power
    simp only [Nat.add_sub_cancel] at P
    rw [mapEq,P,relabelChoi_productSeparable_iff]
    exact hn
  obtain ⟨T,TPPT,Ttrace,TI,q,QR⟩:=
    actual_constant_sink_from_raw_links H Ch S.cert zeroCh S.nonzero nsep
  refine ⟨_,inferInstance,inferInstance,T,TPPT,Ttrace,?_,q,?_⟩
  · intro j j0
    cases j with
    | zero => omega
    | succ k =>
      rw [mapPower0_succ,TI]
      omega
  · intro Z
    change mapPower0 T ((m+1)+1) Z=_
    rw [mapPower0_succ]
    exact QR Z

/-- The true fourth power preserves entanglement while the fifth
power is a constant rank-one reset on all trace-one inputs. -/
theorem product_zeros_four_link_constant_fifth :
    ∃ K : Type,∃ f : Fintype K,∃ d : DecidableEq K,∃ T : Mat K→ₗ[ℂ]Mat K,
      ((J T).PosSemidef ∧ ptWord (J T)=J T ∧ ptLabel (J T)=J T) ∧
      (∀ Z,(T Z).trace=Z.trace) ∧
      (∀ j : ℕ,0<j→(productSeparable (J (mapPower0 T j))↔5≤j)) ∧
      ∃ q : K,∀ Z,mapPower0 T 5 Z=Z.trace•Matrix.stdBasisMatrix q q 1 :=
  ppt_exact_index_with_constant_power 3

#print axioms actual_constant_sink_from_raw_links
#print axioms ppt_exact_index_with_constant_power
#print axioms product_zeros_four_link_constant_fifth
end
end LeanSuite.PPTSlot
