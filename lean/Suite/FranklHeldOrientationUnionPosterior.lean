import Suite.FranklHeldOrientationEtaThinningAtInput
import Suite.FranklHeldOrientationPhysicalCountMarginal
import Suite.FranklHeldOrientationSiteInformationD

namespace FranklHeldOrientationUnionPosterior
open Real Set Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorHistoricalSeed FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorHeldReference FranklHeldOrientationEtaThinning
open FranklHeldOrientationPhysicalCountChannel FranklHeldOrientationPhysicalCountMarginal
open FranklV22YZEndpointGibbs FranklHeldOrientationBinomialTiltEight
open Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem category_supported_value {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (w : Ω→ℝ) (w0 : ∀ z,0≤w z) (w1 : ∑ z,w z=1)
    (o : Ω→A) (df : Ω) (f : Ω→B) (b : A) (k : B)
    (B : 0<commonMass w o b) (H : ∀ z,o z=b→f z=k) :
    categoryLaw w o df f b k=1 := by
  unfold categoryLaw oneReturnEvent
  trans ∑ z,commonLaw w o df b z
  · apply sum_congr rfl
    intro z _
    by_cases C : f z=k
    · simp [C]
    · have N : o z≠b := fun V=> C (H z V)
      simp [C,commonLaw,B.ne',commonJoint,N]
  · exact (common_law_exact_factor w o df w0 w1).2.2.2.1 b

theorem category_bernoulli_false_of_normalized {Ω A : Type*} [Fintype Ω] [Fintype A]
    (w : Ω→ℝ) (w0 : ∀ z,0≤w z) (w1 : ∑ z,w z=1)
    (o : Ω→A) (df : Ω) (f : Ω→Bool) (b : A) :
    categoryLaw w o df f b false=1-categoryLaw w o df f b true := by
  have S := categoryLaw_normalized w w0 w1 o df f b
  rw [Fintype.sum_bool] at S
  linarith

/-- The true coarse input law at the positive deterministic union bit. -/
theorem positive_union_count_reference {Ω : Type*} [Fintype Ω]
    (w : Ω→ℝ) (w0 : ∀ z,0≤w z) (w1 : ∑ z,w z=1) (df : Ω)
    (c : Ω→Fin 3) (r : ℝ) (R : r∈Ioo (0:ℝ) 1)
    (M : ∀ k,push c w k=seedQ r k) :
    let G := fun z=>decide (c z≠0)
    0<commonMass w G true ∧ categoryLaw w G df c true 0=0 ∧
    categoryLaw w G df c true 1=positiveCountOne r := by
  dsimp only
  let G := fun z=>decide (c z≠0)
  change 0<commonMass w G true ∧ categoryLaw w G df c true 0=0 ∧
    categoryLaw w G df c true 1=positiveCountOne r
  have F : commonMass w G true=seedQ r 1+seedQ r 2 := by
    rw [←M,←M]
    unfold commonMass commonJoint push
    simp only [sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro z _
    have cases3 (k : Fin 3) : k=0 ∨ k=1 ∨ k=2 := by fin_cases k <;> decide
    rcases cases3 (c z) with H|H|H <;>
      simp [G,H,show (0:Fin 3)≠1 by decide,show (0:Fin 3)≠2 by decide,
        show (1:Fin 3)≠0 by decide,show (1:Fin 3)≠2 by decide,
        show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  have P : 0<commonMass w G true := by rw [F]; exact add_pos (seed_pos r R 1) (seed_pos r R 2)
  refine ⟨P,?_,?_⟩
  · unfold categoryLaw oneReturnEvent
    apply sum_eq_zero
    intro z _
    rw [commonLaw,if_neg P.ne']
    by_cases E : c z=0 <;> simp [E,commonJoint,G]
  · rw [positiveCountOne,←F,←M]
    unfold categoryLaw oneReturnEvent push
    rw [sum_filter,sum_div]
    apply sum_congr rfl
    intro z _
    rw [commonLaw,if_neg P.ne']
    by_cases E : c z=1 <;> simp [E,commonJoint,G,show (1:Fin 3)≠0 by decide]

theorem category_nonnegative {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (w : Ω→ℝ) (w0 : ∀ z,0≤w z) (w1 : ∑ z,w z=1)
    (o : Ω→A) (df : Ω) (f : Ω→B) (b : A) (k : B) :
    0≤categoryLaw w o df f b k := by
  unfold categoryLaw oneReturnEvent
  apply sum_nonneg
  intro z _
  split
  · exact (common_law_exact_factor w o df w0 w1).2.2.1 b z
  · exact le_rfl

theorem positive_atom_has_witness {Ω A : Type*} [Fintype Ω] [Fintype A]
    (w : Ω→ℝ) (o : Ω→A) (b : A) (B : 0<commonMass w o b) :
    ∃ z,o z=b ∧ 0<w z := by
  by_contra! H
  have C : commonMass w o b≤0 := by
    unfold commonMass commonJoint
    apply sum_nonpos
    intro z _
    by_cases V : o z=b
    · simpa [V] using H z V
    · simp [V]
  exact (not_lt_of_ge C) B

theorem category_avoids_value {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (w : Ω→ℝ) (o : Ω→A) (df : Ω) (f : Ω→B) (b : A) (k : B)
    (B : 0<commonMass w o b) (H : ∀ z,o z=b→f z≠k) :
    categoryLaw w o df f b k=0 := by
  unfold categoryLaw oneReturnEvent
  apply sum_eq_zero
  intro z _
  by_cases E : f z=k
  · have N : o z≠b := fun h => H z h E
    simp [E,commonLaw,commonJoint,B.ne',N]
  · simp [E]

theorem category_zero_union {A R : Type*} [Fintype A] [Fintype R] {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (J : j≠0) (i : Fin M)
    (obs : A×A→R) (df : (A×A)×(Fin j→A×A)) (b : R)
    (G : ∀ a,obs a=b → countBit (H a.1 i) (H a.2 i)=0) :
    let w := retainedSourceAndReturns p d H X j
    let o := obs ∘ Prod.fst
    let c := (fun a : A×A=>countBit (H a.1 i) (H a.2 i)) ∘ Prod.fst
    let u := retainedHighPoolBit (j:=j) H i
    0<commonMass w o b →
    (∀ k, categoryLaw w o df c b k=(if k=0 then 1 else 0)) ∧
    (∀ q, categoryLaw w o df u b q=(if q=false then 1 else 0)) := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let o := obs ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let c := (fun a : A×A=>countBit (H a.1 i) (H a.2 i)) ∘
      (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let u := retainedHighPoolBit (j:=j) H i
  intro B
  have W := retained_original_and_returns_normalized p p0 p1 d H X j
  have C (k) : categoryLaw w o df c b k=(if k=0 then 1 else 0) := by
    by_cases E : k=0
    · subst k
      rw [if_pos rfl]
      exact category_supported_value w W.1 W.2 o df c b 0 B (fun z Z=>G z.1 Z)
    · rw [if_neg E]
      exact category_avoids_value w o df c b k B (fun z Z=>by
        change c z≠k
        rw [show c z=0 from G z.1 Z]
        exact Ne.symm E)
  have V := actual_posterior_count_drives_pool p p0 p1 d H X i j J obs df b B
  change categoryLaw w o df u b true=∑ k,categoryLaw w o df c b k*sourceSeedPresence j k at V
  simp_rw [C] at V
  rw [Fin.sum_univ_three] at V
  norm_num [sourceSeedPresence,Fin.ext_iff] at V
  refine ⟨C,?_⟩
  intro q
  cases q
  · simpa [V] using category_bernoulli_false_of_normalized w W.1 W.2 o df u b
  · simpa using V

theorem fin_count_one_divergence (P Q : Fin 3→ℝ) (P0 : P 0=0) (Q0 : Q 0=0)
    (P1 : ∑ k,P k=1) (Q1 : ∑ k,Q k=1) :
    KL P Q=FranklV22YZEarlyCountCurvature.KL (P 1) (Q 1) := by
  rw [Fin.sum_univ_three,P0,zero_add] at P1
  rw [Fin.sum_univ_three,Q0,zero_add] at Q1
  unfold KL FranklV22YZEarlyCountCurvature.KL
  rw [Fin.sum_univ_three,P0,zero_mul,zero_add,show P 2=1-P 1 by linarith,
    show Q 2=1-Q 1 by linarith]

theorem bool_false_divergence (P Q : Bool→ℝ) (P1 : ∑ k,P k=1) (Q1 : ∑ k,Q k=1) :
    KL P Q=FranklV22YZEarlyCountCurvature.KL (P false) (Q false) := by
  rw [Fintype.sum_bool] at P1 Q1
  unfold KL FranklV22YZEarlyCountCurvature.KL
  rw [Fintype.sum_bool,show P true=1-P false by linarith,show Q true=1-Q false by linarith]
  ring


open FranklV22YZReceiptFuture FranklV22YZExteriorS4ConditionalInfo
open FranklV22YZLateS30RawPayments (finiteKL countReceiptInfo)

theorem actual_union_conditioned_site_information {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    {M N j : ℕ} (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (J : j≠0) (i : Fin M)
    (obs : A×A→R) (df : (A×A)×(Fin j→A×A)) (down : R→Bool)
    (D : ∀ a,decide (countBit (H a.1 i) (H a.2 i)≠0)=down (obs a))
    (rI : originalHighSitePresence p H i∈Ioo (0:ℝ) 1) (E : ℝ)
    (Eη : eta (sourceThinning j) (positiveCountOne (originalHighSitePresence p H i))≤E) :
    let w := retainedSourceAndReturns p d H X j
    let o := obs ∘ Prod.fst
    let c := (fun a : A×A=>countBit (H a.1 i) (H a.2 i)) ∘ Prod.fst
    let u := retainedHighPoolBit (j:=j) H i
    let G := fun z=>decide (c z≠0)
    cond w u G-cond w u o ≤ E*(cond w c G-cond w c o) := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let o := obs ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let cb (a : A×A) := countBit (H a.1 i) (H a.2 i)
  let c := cb ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let u := retainedHighPoolBit (j:=j) H i
  let gb (a : A×A) := decide (cb a≠0)
  let g := gb ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let r := originalHighSitePresence p H i
  let t := positiveCountOne r
  let a := sourceThinning j
  have W := retained_original_and_returns_normalized p p0 p1 d H X j
  have CM (k) : push c w k=seedQ r k := by
    rw [←unit_category_is_push w W.2 df c]
    exact actual_retained_site_count_binomial p p0 p1 d H X i df k
  have GT := positive_union_count_reference w W.1 W.2 df c r rI CM
  change 0<commonMass w g true ∧ categoryLaw w g df c true 0=0 ∧
    categoryLaw w g df c true 1=t at GT
  have GU : categoryLaw w g df u true false=a*t := by
    have V := actual_posterior_count_drives_pool p p0 p1 d H X i j J gb df true GT.1
    change categoryLaw w g df u true true=∑ k,categoryLaw w g df c true k*sourceSeedPresence j k at V
    rw [category_bernoulli_false_of_normalized w W.1 W.2 g df u true,V,
      exact_positive_count_absence j _ (categoryLaw_normalized w W.1 W.2 g df c true) GT.2.1,
      GT.2.2]
  have Mass (b : R) (B : 0<commonMass w o b) : 0<commonMass w g (down b) := by
    obtain ⟨z,O,Z⟩ := positive_atom_has_witness w o b B
    have GG : g z=down b := by change gb z.1=down b; rw [show gb z.1=down (o z) from D z.1,O]
    rw [←GG]
    exact common_receipt_mass_positive_of_witness w W.1 g z Z
  have S (b : R) (B : 0<commonMass w o b) :
      finiteKL (categoryLaw w o df u b) (categoryLaw w g df u (down b)) ≤
        E*finiteKL (categoryLaw w o df c b) (categoryLaw w g df c (down b)) := by
    have C := Mass b B
    cases Z : down b
    · have A0 : ∀ z,obs z=b→cb z=0 := by
        intro z Z'
        have F := D z
        rw [Z',Z] at F
        exact not_not.mp (of_decide_eq_false F)
      have G0 : ∀ z,gb z=false→cb z=0 := fun z Z'=>not_not.mp (of_decide_eq_false Z')
      have A := category_zero_union p p0 p1 d H X J i obs df b A0 B
      have R := category_zero_union p p0 p1 d H X J i gb df false G0 (by rwa [Z] at C)
      rw [show categoryLaw w o df c b=categoryLaw w g df c false from funext (fun k=>(A.1 k).trans (R.1 k).symm),
          show categoryLaw w o df u b=categoryLaw w g df u false from funext (fun k=>(A.2 k).trans (R.2 k).symm)]
      simp [finiteKL]
    · have A1 : ∀ z,obs z=b→cb z≠0 := by
        intro z Z'
        have F := D z
        rw [Z',Z] at F
        exact of_decide_eq_true F
      have K0 : categoryLaw w o df c b 0=0 :=
        category_avoids_value w o df c b 0 B (fun z O=>A1 z.1 O)
      change KL (categoryLaw w o df u b) (categoryLaw w g df u true) ≤
        E*KL (categoryLaw w o df c b) (categoryLaw w g df c true)
      rw [bool_false_divergence _ _ (categoryLaw_normalized w W.1 W.2 o df u b)
        (categoryLaw_normalized w W.1 W.2 g df u true),GU,
        fin_count_one_divergence _ _ K0 GT.2.1 (categoryLaw_normalized w W.1 W.2 o df c b)
          (categoryLaw_normalized w W.1 W.2 g df c true),GT.2.2]
      have L := actual_positive_g_fibre_absence_eta p p0 p1 d H X J i obs df b A1 r rI B
      apply L.trans
      apply mul_le_mul_of_nonneg_right Eη
      apply FranklV22YZEarlyOrientationVariational.KL_nonneg_exact (positive_count_one_inside rI)
      refine ⟨category_nonnegative w W.1 W.2 o df c b 1,?_⟩
      have P := categoryLaw_normalized w W.1 W.2 o df c b
      rw [Fin.sum_univ_three,K0,zero_add] at P
      linarith only [P,category_nonnegative w W.1 W.2 o df c b 2]
  have Sum : countReceiptInfo (commonMass w o) (categoryLaw w o df u)
      (fun b=>categoryLaw w g df u (down b)) ≤ E*countReceiptInfo (commonMass w o)
        (categoryLaw w o df c) (fun b=>categoryLaw w g df c (down b)) := by
    unfold countReceiptInfo
    rw [mul_sum]
    apply sum_le_sum
    intro b _
    have m := (common_law_exact_factor w o df W.1 W.2).1 b
    rcases eq_or_lt_of_le m with Z|Z
    · simp [←Z]
    · rw [mul_left_comm E]
      exact mul_le_mul_of_nonneg_left (S b Z) m
  rw [actual_nested_conditional_KL_entropy_gap w W.1 W.2 g o down (fun z=>D z.1) df u,
      actual_nested_conditional_KL_entropy_gap w W.1 W.2 g o down (fun z=>D z.1) df c] at Sum
  exact Sum

end
end FranklHeldOrientationUnionPosterior
#print axioms FranklHeldOrientationUnionPosterior.positive_union_count_reference
#print axioms FranklHeldOrientationUnionPosterior.actual_union_conditioned_site_information
