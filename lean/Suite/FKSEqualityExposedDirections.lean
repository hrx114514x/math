import Suite.FKSEqualityConicClosed
import Suite.FKSEqualityPrescribedFace

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def matchings (ed : E → Finset V) : Finset (Finset E) := open Classical in
  Finset.univ.filter (Matching ed)

theorem mem_matchings (ed : E → Finset V) (m : Finset E) :
    m∈matchings ed ↔ Matching ed m := by
  classical
  simp [matchings]

theorem contLinear_price_representation (f : (E → ℝ) →L[ℝ] ℝ) (z : E → ℝ) :
    f z = objective (fun e => f (Pi.single e 1)) z := by
  classical
  have h : (∑ e : E, z e • ((Pi.single e 1) : E → ℝ))=z := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero]
    simp [Finset.sum_ite_eq,Finset.sum_ite_eq']
  calc
    _ = f (∑ e : E, z e • ((Pi.single e 1) : E → ℝ)) := congrArg f h.symm
    _ = _ := by
      rw [map_sum,objective]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]

theorem listCone_contains_generator {I X : Type} [DecidableEq I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (v : I → X) (S : Finset I) (i : I) (hi : i∈S) :
    v i ∈ listCone v S := by
  classical
  refine ⟨fun j => if j=i then 1 else 0,fun j _ => by by_cases h : j=i <;> simp [h],?_⟩
  simp only [ite_smul,one_smul,zero_smul]
  simp [Finset.sum_ite_eq',hi]

/-- An actual reverse direction from p to the discount target lies in
    the finite matching cone whenever all supporting prices agree.
    The closedness is proved from finite nonnegative representations,
    rather than inferred from arbitrary cone duality. -/
theorem prescribedFace_reverse_in_cone (ed : E → Finset V) (x : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x) (hp : ∀ e, 0 < x e)
    (p : E → ℝ) (hP : p∈prescribedFace ed x) :
    (edgeMass ed x - p) ∈ listCone (fun m => indicatorReal m-edgeMass ed x) (matchings ed) := by
  classical
  let y := edgeMass ed x
  let v (m : Finset E) := indicatorReal m - y
  let M := matchings ed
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
  have hw (m : Finset E) (hm : Matching ed m) : matchingScore w m≤objective w y := by
    have HH := hn (v m) (listCone_contains_generator v M m ((mem_matchings ed m).mpr hm))
    change f (indicatorReal m-y) ≤ 0 at HH
    rw [map_sub,contLinear_price_representation f (indicatorReal m),contLinear_price_representation f y,
      objective_indicator] at HH
    exact sub_nonpos.mp HH
  rw [prescribedFace_eq_allSupportingEqualities ed x he hx hp] at hP
  have hEq := hP.2 w hw
  change r < f (y-p) at hR
  rw [map_sub,contLinear_price_representation f y,contLinear_price_representation f p] at hR
  change objective w p=objective w y at hEq
  rw [hEq,sub_self] at hR
  exact (not_lt_of_ge hr.le) hR

#print axioms prescribedFace_reverse_in_cone
end
end FKS
