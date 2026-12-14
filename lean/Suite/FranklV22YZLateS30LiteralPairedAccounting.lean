import Suite.FranklV22YZLateS30RawAccountFinish
import Suite.FranklV22YZLateS30LiteralPooledReceipt
import Suite.FranklV10MaskedCoarsen

namespace FranklV22YZLateS30LiteralPrefix
open Real Set Finset
open scoped BigOperators
open FranklV22YZLateS30RawPayments (countReceiptInfo finiteKL)
open FranklV10MaskedCoarsen (fiberMass fiber_coarsen)

section CountEntropy
variable {Ω J C T : Type*} [Fintype Ω] [Fintype J] [Fintype C] [Fintype T] [DecidableEq T] [DecidableEq C]

theorem category_mass_posterior_factor
    (law : Ω→ℝ) (pre : Ω→J) (count : Ω→T) (fallback : T)
    (N0 : ∀ x,0≤law x) (j : J) (t : T) :
    prefixMass law pre j*categoryPosterior law pre count fallback j t=categoryMass law pre count j t := by
  classical
  by_cases E : prefixMass law pre j=0
  · have A : categoryMass law pre count j t≤prefixMass law pre j := by
      rw [←categoryMass_total law pre count j]
      exact Finset.single_le_sum (fun u _=>categoryMass_nonnegative law pre count N0 j u) (Finset.mem_univ t)
    have H := le_antisymm (A.trans_eq E) (categoryMass_nonnegative law pre count N0 j t)
    rw [E,zero_mul,H]
  · simp only [categoryPosterior,E,if_false]
    field_simp [E]

private theorem category_eq_fiber {B : Type*} [DecidableEq B]
    (law : Ω→ℝ) (pre : Ω→B) (count : Ω→T) (b : B) (t : T) :
    categoryMass law pre count b t=fiberMass Finset.univ
      (fun x=>if count x=t then law x else 0) pre b := by
  classical
  unfold categoryMass fiberMass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases H : pre x=b <;> by_cases K : count x=t <;> simp [H,K]

theorem categoryMass_coarsen (law : Ω→ℝ) (fine : Ω→J) (forget : J→C)
    (count : Ω→T) (c : C) (t : T) :
    categoryMass law (forget ∘ fine) count c t=
      ∑ j∈Finset.univ.filter (fun j=>forget j=c),categoryMass law fine count j t := by
  classical
  simp_rw [category_eq_fiber]
  exact fiber_coarsen Finset.univ (fun x=>if count x=t then law x else 0) fine forget c

/-- Finite conditional entropy of the count symbol, with original
joint masses and its literal conditional probabilities. -/
noncomputable def categoricalCountEntropy {B : Type*} [Fintype B]
    (law : Ω→ℝ) (pre : Ω→B) (count : Ω→T) (fallback : T) :=
  -(∑ j,∑ t, categoryMass law pre count j t*log (categoryPosterior law pre count fallback j t))

theorem actual_count_information_is_conditional_entropy_drop
    (law : Ω→ℝ) (fine : Ω→J) (forget : J→C) (count : Ω→T) (fallback : T)
    (N0 : ∀ x,0≤law x) :
    countReceiptInfo (prefixMass law fine) (categoryPosterior law fine count fallback)
      (fun j=>categoryPosterior law (forget ∘ fine) count fallback (forget j))=
    categoricalCountEntropy law (forget ∘ fine) count fallback-
      categoricalCountEntropy law fine count fallback := by
  classical
  let G (j : J) (t : T) := log (categoryPosterior law (forget ∘ fine) count fallback (forget j) t)
  let V (j : J) := ∑ t,categoryMass law fine count j t*G j t
  have Map : (Finset.univ : Finset J).toSet.MapsTo forget (Finset.univ : Finset C) := by simp
  have F := Finset.sum_fiberwise_of_maps_to Map V
  have Agg :
      (∑ j,∑ t,categoryMass law fine count j t*G j t)=
      ∑ c,∑ t,categoryMass law (forget ∘ fine) count c t*
        log (categoryPosterior law (forget ∘ fine) count fallback c t) := by
    change (∑ j,V j)=_
    rw [←F]
    apply Finset.sum_congr rfl
    intro c _
    unfold V
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    calc
      _ = ∑ j∈Finset.univ.filter (fun j=>forget j=c),
          categoryMass law fine count j t*log (categoryPosterior law (forget ∘ fine) count fallback c t) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [G,(Finset.mem_filter.mp hj).2]
      _ = _ := by rw [←Finset.sum_mul,←categoryMass_coarsen]
  unfold countReceiptInfo finiteKL categoricalCountEntropy
  simp_rw [Finset.mul_sum,←mul_assoc,category_mass_posterior_factor law fine count fallback N0,
    mul_sub,Finset.sum_sub_distrib]
  rw [show (∑ j,∑ t,categoryMass law fine count j t*
        log (categoryPosterior law (forget ∘ fine) count fallback (forget j) t))=_ from Agg]
  ring

end CountEntropy
end FranklV22YZLateS30LiteralPrefix
#print axioms FranklV22YZLateS30LiteralPrefix.actual_count_information_is_conditional_entropy_drop

namespace FranklV22YZLateS30LiteralPrefix
open Real Set Finset
open scoped BigOperators
open FranklV10MaskedCoarsen (fiberMass fiber_coarsen)

section Hinge
variable {Ω P C : Type*} [Fintype Ω] [Fintype P] [Fintype C] [DecidableEq C]

private theorem prefixMass_to_fibre {A : Type*} [DecidableEq A]
    (law : Ω→ℝ) (pre : Ω→A) (a : A) :
    prefixMass law pre a=fiberMass Finset.univ law pre a := by
  classical
  unfold prefixMass fiberMass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases H : pre x=a <;> simp [H]

private theorem omitMass_to_fibre {A : Type*} [DecidableEq A]
    (law : Ω→ℝ) (pre : Ω→A) (isOmitted : Ω→Bool) (a : A) :
    bitMass law pre isOmitted a true=
      fiberMass Finset.univ (fun x=>if isOmitted x=true then law x else 0) pre a := by
  classical
  unfold bitMass fiberMass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases H : pre x=a <;> by_cases G : isOmitted x=true <;> simp [H,G]

theorem prefix_mass_projection (law : Ω→ℝ) (pre : Ω→P) (forget : P→C) (c : C) :
    prefixMass law (forget ∘ pre) c=
      ∑ a∈Finset.univ.filter (fun a=>forget a=c),prefixMass law pre a := by
  classical
  simp_rw [prefixMass_to_fibre]
  exact fiber_coarsen Finset.univ law pre forget c

theorem true_omit_mass_projection (law : Ω→ℝ) (pre : Ω→P) (isOmitted : Ω→Bool)
    (forget : P→C) (c : C) :
    bitMass law (forget ∘ pre) isOmitted c true=
      ∑ a∈Finset.univ.filter (fun a=>forget a=c),bitMass law pre isOmitted a true := by
  classical
  simp_rw [omitMass_to_fibre]
  exact fiber_coarsen Finset.univ (fun x=>if isOmitted x=true then law x else 0) pre forget c

noncomputable def exact_prefix_hinge {A : Type*} [Fintype A]
    (law : Ω→ℝ) (pre : Ω→A) (isOmitted : Ω→Bool) :=
  (0.50:ℝ)*(∑ a,prefixMass law pre a*max 0 (0.09-forecast law pre isOmitted a))

theorem weighted_hinge_unnormalized {A : Type*}
    (law : Ω→ℝ) (pre : Ω→A) (isOmitted : Ω→Bool) (a : A) (N0 : ∀ x,0≤law x) :
    prefixMass law pre a*max 0 (0.09-forecast law pre isOmitted a)=
      max 0 (0.09*prefixMass law pre a-bitMass law pre isOmitted a true) := by
  have A := bitMass_nonneg law pre isOmitted a true N0
  have B := bitMass_nonneg law pre isOmitted a false N0
  have E := prefixMass_split law pre isOmitted a
  have M : 0≤prefixMass law pre a := by linarith only [A,B,E]
  by_cases Z : prefixMass law pre a=0
  · have X : bitMass law pre isOmitted a true=0 := by linarith only [A,B,E,Z]
    simp [Z,X]
  · rw [mul_max_of_nonneg _ _ M,mul_zero]
    congr 1
    unfold forecast
    field_simp [Z] <;> ring

/-- B.5's actual original hinge difference is paid by refinement of the
early prefix to the later common copied cut. This finite proof uses
the exact original forecast even on the endpoints and zero-mass fibres. -/
theorem exact_original_hinge_refinement (law : Ω→ℝ) (fine : Ω→P)
    (forget : P→C) (isOmitted : Ω→Bool) (N0 : ∀ x,0≤law x) :
    exact_prefix_hinge law (forget ∘ fine) isOmitted≤exact_prefix_hinge law fine isOmitted := by
  classical
  unfold exact_prefix_hinge
  simp_rw [weighted_hinge_unnormalized law _ isOmitted _ N0]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let e (a : P) := 0.09*prefixMass law fine a-bitMass law fine isOmitted a true
  have F := Finset.sum_fiberwise_of_maps_to
    (show (Finset.univ : Finset P).toSet.MapsTo forget (Finset.univ : Finset C) by simp)
    (fun a=>max 0 (e a))
  change (∑ c,max 0 (0.09*prefixMass law (forget ∘ fine) c-
    bitMass law (forget ∘ fine) isOmitted c true))≤∑ a,max 0 (e a)
  rw [←F]
  apply Finset.sum_le_sum
  intro c _
  rw [prefix_mass_projection law fine forget c,true_omit_mass_projection law fine isOmitted forget c,
    Finset.mul_sum,←Finset.sum_sub_distrib]
  apply max_le
  · exact Finset.sum_nonneg (fun a _=>le_max_left _ _)
  · exact Finset.sum_le_sum (fun a _=>le_max_right _ _)

end Hinge
end FranklV22YZLateS30LiteralPrefix
#print axioms FranklV22YZLateS30LiteralPrefix.exact_original_hinge_refinement

namespace FranklV22YZLateS30LiteralPrefix
open Real Set
open FranklV22YZEarlyRawTransfer
open FranklV22YZLateS30RawAccount (originalR originalB originalL rawJ literal_J_over_r lateScore)

noncomputable def genuineEarlyPayment
    (Δearly tEarly hingeEarly hingeLate independentEarly traceDebit : ℝ) :=
  sourceθ*(Δearly+0.01746*tEarly+hingeEarly+0.000072+originalB*independentEarly)+
    originalL*traceDebit-sourceθ*0.01746*tEarly+
    sourceθ*(0.50*hingeLate-hingeEarly)

noncomputable def physicalHighPaired
    (m ζ Δearly Δlate independentEarly independentLate commonMask traceDebit : ℝ) :=
  sourceθ*(Δearly+originalB*independentEarly)+originalR*(Δlate+originalB*independentLate+
    originalL*commonMask)+originalL*(traceDebit+rawJ m ζ)

/-- Exact B.5 Step 2 addition of both physical contributions. The true
hinge and early trace allocation cancel algebraically; neither pooled
receiving charge is dropped. -/
theorem actual_B5_early_late_identity
    (m ζ Δearly Δlate tEarly hingeEarly hingeLate independentEarly independentLate commonMask traceDebit pooled : ℝ) :
    genuineEarlyPayment Δearly tEarly hingeEarly hingeLate independentEarly traceDebit+
       originalR*lateScore m ζ Δlate hingeLate independentLate commonMask pooled =
    physicalHighPaired m ζ Δearly Δlate independentEarly independentLate commonMask traceDebit+
       originalR*pooled+sourceθ*0.000072 := by
  unfold genuineEarlyPayment lateScore physicalHighPaired
  rw [literal_J_over_r]
  have H : originalR≠0 := by norm_num [originalR,sourceθ,sourceS]
  field_simp [H] <;> ring

theorem actual_B5_early_payment_from_charged_terms
    {Δearly tEarly hingeEarly hingeLate independentEarly traceDebit : ℝ}
    (Scalar : 0≤Δearly+0.01746*tEarly+hingeEarly+0.000072)
    (Receiver : 0 ≤ independentEarly)
    (Stop : sourceθ*0.01746*tEarly≤originalL*traceDebit)
    (Hinge : hingeEarly≤0.50*hingeLate) :
    0≤genuineEarlyPayment Δearly tEarly hingeEarly hingeLate independentEarly traceDebit := by
  have B0 : 0≤originalB := by norm_num [originalB,sourceT,sourceν,sourceΓ,sourceS]
  have T0 : 0≤sourceθ := by norm_num [sourceθ,sourceS]
  unfold genuineEarlyPayment
  have X := mul_nonneg T0 (add_nonneg Scalar (mul_nonneg B0 Receiver))
  have Z := mul_nonneg T0 (sub_nonneg.mpr Hinge)
  linarith only [X,Z,Stop]

end FranklV22YZLateS30LiteralPrefix
#print axioms FranklV22YZLateS30LiteralPrefix.actual_B5_early_late_identity
#print axioms FranklV22YZLateS30LiteralPrefix.actual_B5_early_payment_from_charged_terms
