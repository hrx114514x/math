import Suite.PPTV24GrowingSeedAnalyticInverse
open scoped Topology
open Filter
namespace LeanSuite.PPTSlot
noncomputable section
set_option maxHeartbeats 1200000
variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ P] [FiniteDimensional ℂ E] [CompleteSpace P] [CompleteSpace E]

theorem seed_full_parameter_analytic_inverse
    (F : P × E→E) (a : P) (p : E)
    (fa : AnalyticAt ℂ F (a,p)) (D : E→L[ℂ]E)
    (fd : HasStrictFDerivAt (fun b=>F (a,b)) D p) (di : Function.Injective D) :
    ∃ G : P × E→E, AnalyticAt ℂ G (a,F (a,p)) ∧ G (a,F (a,p))=p ∧
      (∀ᶠ x in 𝓝 (a,F (a,p)), F (x.1,G x)=x.2) ∧
      (∀ᶠ y in 𝓝 (a,p), G (y.1,F y)=y.2) := by
  let pr := ContinuousLinearMap.fst ℂ P E
  let sr := ContinuousLinearMap.snd ℂ P E
  let H (x : P × E) := (x.1,F x)
  let C := fderiv ℂ F (a,p)
  let L : P×E→L[ℂ]P×E := pr.prod C
  have pa : HasStrictFDerivAt pr pr (a,p) := pr.hasStrictFDerivAt
  have hf : HasStrictFDerivAt H L (a,p) := pa.prodMk fa.hasStrictFDerivAt
  have ha : AnalyticAt ℂ H (a,p) := (pr.analyticAt _).prod fa
  let q : E→L[ℂ]P × E := (0: E→L[ℂ]P).prod (ContinuousLinearMap.id ℂ E)
  have qd : HasStrictFDerivAt (fun e : E=>(a,e)) q p :=
    (hasStrictFDerivAt_const a p).prodMk (hasStrictFDerivAt_id p)
  have eqD : C.comp q=D := (fa.hasStrictFDerivAt.comp p qd).hasFDerivAt.unique fd.hasFDerivAt
  have Li : Function.Injective (L : (P×E)→ₗ[ℂ](P×E)) := by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z h
    have e0 : z.1=0 := congrArg Prod.fst h
    have e1 : C z=0 := congrArg Prod.snd h
    have ee : q z.2=z := Prod.ext e0.symm rfl
    have d0 : D z.2=0 := by rw [←eqD]; exact (congrArg C ee).trans e1
    exact Prod.ext e0 (di (d0.trans D.map_zero.symm))
  have li : Function.Injective (L : (P×E)→ₗ[ℂ](P×E)) := Li
  have ls : Function.Surjective (L : (P×E)→ₗ[ℂ](P×E)) := LinearMap.injective_iff_surjective.mp li
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr li) (LinearMap.range_eq_top.mpr ls)
  have he : (e:(P×E)→L[ℂ](P×E))=L := ContinuousLinearMap.ext (fun _=>rfl)
  have hE : HasStrictFDerivAt H (e:(P×E)→L[ℂ](P×E)) (a,p) := he ▸ hf
  let pp := hE.toPartialHomeomorph H
  let J := hE.localInverse H e (a,p)
  have jA : AnalyticAt ℂ J (H (a,p)) := 
    pp.analyticAt_symm' hE.mem_toPartialHomeomorph_source ha hE.hasFDerivAt.fderiv
  have jp := hE.localInverse_apply_image
  have jR := hE.eventually_right_inverse
  let G := sr∘J
  have c : AnalyticAt ℂ G (a,F (a,p)) :=
    AnalyticAt.comp (f:=J) (g:=sr) (sr.analyticAt (J (a,F (a,p)))) jA
  refine ⟨G,c,congrArg Prod.snd jp,?_,?_⟩
  · filter_upwards [jR] with x hx
    have xx : H (J x)=x := hx
    have e' : (H (J x)).1=x.1 := congrArg Prod.fst xx
    have e : (J x).1=x.1 := e'
    have eq : F ((J x).1,(J x).2)=x.2 := congrArg Prod.snd xx
    rw [e] at eq
    exact eq
  · filter_upwards [hE.eventually_left_inverse] with y hy
    exact congrArg Prod.snd hy

#print axioms seed_full_parameter_analytic_inverse
end
end LeanSuite.PPTSlot
