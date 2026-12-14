import Suite.FKSGroupCapacityPrescribedFace
import Suite.FKSEqualityRelativeSegment

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def capacityMatchings (ed : E → Finset V) (b : V→ℕ) : Finset (Finset E) := open Classical in
  Finset.univ.filter (CapacityMatching ed b)

theorem mem_capacityMatchings (ed : E → Finset V) (b : V→ℕ) (m : Finset E) :
    m∈capacityMatchings ed b ↔ CapacityMatching ed b m := by
  classical
  simp [capacityMatchings]

theorem capacity_prescribed_reverse_in_cone (ed : E → Finset V) (b : V→ℕ) (x : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hx : CapacityFeasible ed b x) (hp : ∀ e, 0 < x e)
    (hstrict : ∀ e,(ed e).card=1→x e<1)
    (p : E → ℝ) (hP : p∈capacityPrescribedFace ed b x) :
    (edgeMass ed x - p) ∈ listCone (fun m => indicatorReal m-edgeMass ed x) (capacityMatchings ed b) := by
  classical
  let y := edgeMass ed x
  let v (m : Finset E) := indicatorReal m - y
  let M := capacityMatchings ed b
  let C := listCone v M
  change y-p∈C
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
  have hw (m : Finset E) (hm : CapacityMatching ed b m) : capacityPrice w m≤objective w y := by
    have HH := hn (v m) (listCone_contains_generator v M m ((mem_capacityMatchings ed b m).mpr hm))
    change f (indicatorReal m-y) ≤ 0 at HH
    rw [map_sub,contLinear_price_representation f (indicatorReal m),contLinear_price_representation f y,
      objective_indicator] at HH
    exact sub_nonpos.mp HH
  rw [capacity_prescribed_eq_all_supports ed b x he hx hp hstrict] at hP
  have hEq := hP.2 w hw
  change r < f (y-p) at hR
  rw [map_sub,contLinear_price_representation f y,contLinear_price_representation f p] at hR
  change objective w p=objective w y at hEq
  rw [hEq,sub_self] at hR
  exact (not_lt_of_ge hr.le) hR

theorem capacity_prescribed_reverse_open_segment (ed : E → Finset V) (b : V→ℕ) (x : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hx : CapacityFeasible ed b x) (hxp : ∀ e, 0 < x e)
    (hstrict : ∀ e,(ed e).card=1→x e<1)
    (p : E → ℝ) (hp : p∈capacityPrescribedFace ed b x) :
    ∃ q∈CapacityLawHull ed b, edgeMass ed x∈openSegment ℝ p q := by
  classical
  let y := edgeMass ed x
  let S := capacityMatchings ed b
  obtain ⟨a,ha,hA⟩ := capacity_prescribed_reverse_in_cone ed b x he hx hxp hstrict p hp
  obtain ⟨pY,hY,hy⟩ := general_integer_capacity_FKS ed b x he hx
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
  have hr : CapacityLaw ed b r := by
    refine ⟨fun m => div_nonneg (add_nonneg (ha0 m) (hY.1 m)) hN.le,?_,?_⟩
    · simp only [r,← Finset.sum_div,Finset.sum_add_distrib,hSum,hY.2.1,div_self hN.ne']
    · intro m hm
      by_cases hM : CapacityMatching ed b m
      · exact hM
      · exfalso
        have hmS : m∉S := fun H => hM ((mem_capacityMatchings ed b m).mp H)
        have hY0 : pY m=0 := le_antisymm (le_of_not_gt (fun H => hM (hY.2.2 m H))) (hY.1 m)
        simpa [r,aa,hmS,hY0] using hm
  let q := marginal r
  have hQ : q∈CapacityLawHull ed b := ⟨r,hr,fun _ => rfl⟩
  have hEntry (e : E) : marginal aa e - A*y e = y e-p e := by
    have H := congrFun hA e
    change (∑ m∈S,a m • (indicatorReal m-y)) e = y e-p e at H
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_sub,
      Finset.sum_sub_distrib,← Finset.sum_mul,← filtered_law_linear_marginal] at H
    exact H
  have hQe (e : E) : q e=(marginal aa e+y e)/(A+1) := by
    change marginal r e=_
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
  have hD : 0 < A+2 := by linarith only [hA0]
  refine ⟨q,hQ,1/(A+2),(A+1)/(A+2),one_div_pos.mpr hD,div_pos hN hD,?_,?_⟩
  · field_simp
    <;> ring
  · funext e
    have H := hEntry e
    change (1/(A+2))*p e+((A+1)/(A+2))*q e=y e
    have hAq : (A+1)*q e=marginal aa e+y e := by
      rw [hQe,← mul_div_assoc,mul_div_cancel_left₀ _ hN.ne']
    calc
      _ = (p e+(A+1)*q e)/(A+2) := by ring
      _ = y e := by
        rw [hAq]
        apply (div_eq_iff hD.ne').mpr
        nlinarith only [H]

#print axioms capacity_prescribed_reverse_open_segment
end
end FKS
