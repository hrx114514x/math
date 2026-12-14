import Suite.FKSEqualityRelativeSegment
import Suite.FKSEqualitySupportProfile

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem matching_direction_from_price (ed : E → Finset V) (x d : E → ℝ)
    (hd : ∀ w, SupportsDiscount ed x w → objective w d≤0) :
    d∈listCone (fun m => indicatorReal m-edgeMass ed x) (matchings ed) := by
  classical
  let y := edgeMass ed x
  let v (m : Finset E) := indicatorReal m-y
  let M := matchings ed
  let C := listCone v M
  change d∈C
  by_contra H
  obtain ⟨f,r,hC,hR⟩ := geometric_hahn_banach_closed_point
    (listCone_convex v M) (listCone_closed v M) H
  have hr : 0 < r := by simpa using hC 0 (listCone_zero v M)
  have hn (u : E → ℝ) (hu : u∈C) : f u≤0 := by
    by_contra! hu'
    let t := (r+1)/f u
    have ht : 0 ≤ t := div_nonneg (by linarith only [hr]) hu'.le
    have HH := hC (t • u) (listCone_smul v M t ht hu)
    rw [map_smul,smul_eq_mul,show t=(r+1)/f u from rfl,div_mul_cancel₀ _ hu'.ne'] at HH
    linarith only [HH]
  let w (e : E) := f (Pi.single e 1)
  have hw (m : Finset E) (hm : Matching ed m) : matchingScore w m≤objective w y := by
    have HH := hn (v m) (listCone_contains_generator v M m ((mem_matchings ed m).mpr hm))
    change f (indicatorReal m-y) ≤ 0 at HH
    rw [map_sub,contLinear_price_representation f (indicatorReal m),contLinear_price_representation f y,
      objective_indicator] at HH
    exact sub_nonpos.mp HH
  have hD : f d≤0 := by rw [contLinear_price_representation]; exact hd w hw
  exact (not_lt_of_ge (hD.trans hr.le)) hR

theorem matching_direction_small_step (ed : E → Finset V) (x d : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x)
    (hd : d∈listCone (fun m => indicatorReal m-edgeMass ed x) (matchings ed)) :
    ∃ ε : ℝ, 0 < ε ∧ (edgeMass ed x + ε • d)∈LawHull ed := by
  classical
  let y := edgeMass ed x
  let S := matchings ed
  obtain ⟨a,ha,hA⟩ := hd
  obtain ⟨pY,hY,hy⟩ := general_nonuniform_FKS ed he x hx
  let aa (m : Finset E) := if m∈S then a m else 0
  let A := ∑ m∈S,a m
  have ha0 : ∀ m, 0≤aa m := by
    intro m
    by_cases h : m∈S
    · simpa only [aa,if_pos h] using ha m h
    · simp [aa,h]
  have hSum : (∑ m,aa m)=A := by
    have H : (Finset.univ : Finset (Finset E)).filter (fun m => m∈S)=S := by ext; simp
    simp only [aa,A,← Finset.sum_filter,H]
  have hA0 : 0≤A := Finset.sum_nonneg ha
  have hN : 0 < A+1 := by linarith only [hA0]
  let r (m : Finset E) := (aa m + pY m)/(A+1)
  have hr : Law ed r := by
    refine ⟨fun m => div_nonneg (add_nonneg (ha0 m) (hY.1 m)) hN.le,?_,?_⟩
    · simp only [r,← Finset.sum_div,Finset.sum_add_distrib,hSum,hY.2.1,div_self hN.ne']
    · intro m hm
      by_cases hM : Matching ed m
      · exact hM
      · exfalso
        have hmS : m∉S := fun H => hM ((mem_matchings ed m).mp H)
        have hY0 : pY m=0 := le_antisymm (le_of_not_gt (fun H => hM (hY.2.2 m H))) (hY.1 m)
        simpa [r,aa,hmS,hY0] using hm
  refine ⟨1/(A+1),one_div_pos.mpr hN,r,hr,fun e => ?_⟩
  have hEntry : marginal aa e - A*y e = d e := by
    have H := congrFun hA e
    change (∑ m∈S,a m • (indicatorReal m-y)) e = d e at H
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_sub,
      Finset.sum_sub_distrib,← Finset.sum_mul,← filtered_law_linear_marginal] at H
    exact H
  have hE : marginal r e=(marginal aa e+y e)/(A+1) := by
    unfold marginal
    have HR (m : Finset E) : (if e∈m then r m else 0) =
        (if e∈m then aa m+pY m else 0)/(A+1) := by
      by_cases h : e∈m <;> simp [h,r]
    simp_rw [HR,← Finset.sum_div]
    congr 1
    have H (m : Finset E) : (if e∈m then aa m+pY m else 0) =
        (if e∈m then aa m else 0)+(if e∈m then pY m else 0) := by
      by_cases h : e∈m <;> simp [h]
    simp_rw [H,Finset.sum_add_distrib]
    rw [show (∑ m,if e∈m then pY m else 0)=y e from hy e]
  change marginal r e=y e+(1/(A+1))*d e
  rw [hE]
  have HE : marginal aa e + y e = (A+1)*y e+d e := by linarith only [hEntry]
  rw [HE]
  field_simp [hN.ne']
  <;> ring

def OnSaturatedGroup (ed : E → Finset V) (x : E → ℝ) (e : E) : Prop :=
  ∃ S : Finset E, e∈S ∧ IsSaturatedGroup ed x (fun _ => 0) S

theorem simultaneous_strict_increase_positive (ed : E → Finset V) (x : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x) (hp : ∀ e, 0 < x e) :
    ∃ ε > 0, ∃ q∈LawHull ed, ∀ e,
      q e=edgeMass ed x e+(open Classical in if OnSaturatedGroup ed x e then 0 else ε) := by
  classical
  let d (e : E) : ℝ := if OnSaturatedGroup ed x e then 0 else 1
  have hD (w : E → ℝ) (hw : SupportsDiscount ed x w) : objective w d≤0 := by
    have ⟨hw0,hW⟩ := (supportsDiscount_iff_saturated_prices ed x w he hx hp).mp hw
    apply le_of_eq
    unfold objective
    apply Finset.sum_eq_zero
    intro e _
    by_cases H : 0 < w e
    · obtain ⟨S,hS,_,hG⟩ := hW e H
      have he' : OnSaturatedGroup ed x e := ⟨S,hS,saturated_group_reprice ed x w S hG⟩
      simp [d,he']
    · rw [show w e=0 from le_antisymm (le_of_not_gt H) (hw0 e),zero_mul]
  obtain ⟨ε,hε,hQ⟩ := matching_direction_small_step ed x d he hx
    (matching_direction_from_price ed x d hD)
  refine ⟨ε,hε,edgeMass ed x+ε • d,hQ,fun e => ?_⟩
  change edgeMass ed x e+ε*d e=_
  by_cases H : OnSaturatedGroup ed x e <;> simp [d,H]

/-- All nonzero coordinates outside saturated components of the
    positive support can be increased strictly and simultaneously,
    leaving everything else fixed. -/
theorem FKS_unit_simultaneous_strict_increase (ed : E → Finset V) (x : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x) :
    ∃ ε > 0, ∃ q∈LawHull ed, ∀ e,
      q e=edgeMass ed x e+(open Classical in
        if h : 0<x e then
          (if OnSaturatedGroup (fun f : {f // 0<x f} => ed f.val) (fun f => x f.val) ⟨e,h⟩
          then 0 else ε) else 0) := by
  classical
  let H (e : E) : Prop := 0 < x e
  let X := {f : E // H f}
  let ed' (e : X) := ed e.val
  let x' (e : X) := x e.val
  obtain ⟨ε,hε,q,hq,hEntry⟩ := simultaneous_strict_increase_positive ed' x'
    (fun e => he e.val) (feasible_subtype ed x hx H) (fun e => e.property)
  refine ⟨ε,hε,extendSupportProfile H q, lawHull_extend_labels ed H q hq,fun e => ?_⟩
  by_cases h : 0<x e
  · simpa only [extendSupportProfile,H,dif_pos h,edgeMass,ed',x'] using hEntry ⟨e,h⟩
  · simp [extendSupportProfile,H,h,zero_x_discount ed x hx e h]

#print axioms FKS_unit_simultaneous_strict_increase
end
end FKS
