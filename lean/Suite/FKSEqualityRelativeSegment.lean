import Suite.FKSEqualityExposedDirections

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem filtered_law_linear_marginal (S : Finset (Finset E)) (a : Finset E → ℝ) (e : E) :
    marginal (fun m => if m∈S then a m else 0) e =
      ∑ m∈S,a m * indicatorReal m e := by
  classical
  have H : (Finset.univ : Finset (Finset E)).filter (fun m => m∈S) = S := by ext; simp
  calc
    _ = ∑ m, if m∈S then a m * indicatorReal m e else 0 := by
      unfold marginal
      apply Finset.sum_congr rfl
      intro m _
      by_cases has : e∈m <;> by_cases hm : m∈S <;> simp [indicatorReal,has,hm]
    _ = _ := by rw [← Finset.sum_filter,H]

/-- A feasible point in the described face has a genuine nonzero
    backward segment through y, supported on actual matchings. -/
theorem prescribedFace_reverse_open_segment (ed : E → Finset V) (x : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x) (hxp : ∀ e, 0 < x e)
    (p : E → ℝ) (hp : p∈prescribedFace ed x) :
    ∃ q∈LawHull ed, edgeMass ed x∈openSegment ℝ p q := by
  classical
  let y := edgeMass ed x
  let S := matchings ed
  obtain ⟨a,ha,hA⟩ := prescribedFace_reverse_in_cone ed x he hx hxp p hp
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
  let q := marginal r
  have hQ : q∈LawHull ed := ⟨r,hr,fun _ => rfl⟩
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

#print axioms prescribedFace_reverse_open_segment
end
end FKS
