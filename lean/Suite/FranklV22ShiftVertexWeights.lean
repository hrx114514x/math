import Suite.FranklV22ShiftMeshReplaySound

namespace FranklV22ShiftVertexWeights
open FranklV22ShiftMeshTables FranklV22ShiftMeshReplay FranklV10ShiftMesh

theorem pair_weights {x y s a b : ℝ} (hxy : x<y)
    (hm : a+b=1) (hE : a*x+b*y=s) :
    a=(y-s)/(y-x) ∧ b=1-(y-s)/(y-x) := by
  have ha : a=(y-s)/(y-x) := by
    apply (eq_div_iff (sub_pos.mpr hxy).ne').mpr
    nlinarith only [hE,congrArg (fun t : ℝ => t*y) hm]
  exact ⟨ha,by linarith only [hm,ha]⟩

theorem triple_weights {x y z s a b c Hi Hk Hj η : ℝ} (hxz : x<z)
    (hm : a+b+c=1) (hmean : a*x+b*y+c*z=s)
    (hE : a*Hi+b*Hk+c*Hj=η)
    (hGap : Hk-(z-y)/(z-x)*Hi-(1-(z-y)/(z-x))*Hj>0) :
    let p := (z-y)/(z-x)
    let q := 1-p
    let a₀ := (z-s)/(z-x)
    let b₀ := 1-a₀
    let u := (η-(a₀*Hi+b₀*Hj))/(Hk-p*Hi-q*Hj)
    b=u ∧ a=a₀-p*u ∧ c=b₀-q*u := by
  dsimp only
  let p := (z-y)/(z-x)
  let q := 1-p
  let a₀ := (z-s)/(z-x)
  let b₀ := 1-a₀
  let g := Hk-p*Hi-q*Hj
  have hp : p*x+q*z=y := by
    unfold q p
    field_simp [(sub_pos.mpr hxz).ne']
    ring
  have hs : a+p*b+c+q*b=1 := by
    have hh : p+q=1 := by unfold q; ring
    nlinarith only [hm,congrArg (fun t : ℝ => t*b) hh]
  have hh : (a+p*b)*x+(c+q*b)*z=s := by
    nlinarith only [hmean,congrArg (fun t : ℝ => t*b) hp]
  have hsol : a+p*b=a₀ ∧ c+q*b=b₀ := pair_weights hxz (by linarith only [hs]) hh
  have hb : b=(η-(a₀*Hi+b₀*Hj))/g := by
    apply (eq_div_iff (show g≠0 from ne_of_gt hGap)).mpr
    unfold g
    nlinarith only [hE,congrArg (fun t : ℝ => t*Hi) hsol.1,congrArg (fun t : ℝ => t*Hj) hsol.2]
  change b=(η-(a₀*Hi+b₀*Hj))/g ∧
      a=a₀-p*((η-(a₀*Hi+b₀*Hj))/g) ∧ c=b₀-q*((η-(a₀*Hi+b₀*Hj))/g)
  rw [←hb]
  exact ⟨rfl,by linarith only [hsol.1],by linarith only [hsol.2]⟩

/-- Direct exact rational verification of all relevant three-node
strict chord gaps. This avoids assuming concavity of rounded entries. -/
theorem all_three_node_gaps :
    grid.all (fun i => grid.all (fun j => grid.all (fun k =>
      if bracket i j && decide (i<k ∧ k<j) then
        let p := (mesh j-mesh k)/(mesh j-mesh i)
        decide (0<H k-p*H i-(1-p)*H j)
      else true)))=true := by native_decide

theorem actual_three_node_gap {i j k : ℕ} (hi : i<69) (hj : j<69) (hk : k<69)
    (hb : bracket i j=true) (ho : i<k ∧ k<j) :
    let p := (mesh j-mesh k)/(mesh j-mesh i)
    0<H k-p*H i-(1-p)*H j := by
  have h₁ := List.all_eq_true.mp all_three_node_gaps i (List.mem_range.mpr hi)
  have h₂ := List.all_eq_true.mp h₁ j (List.mem_range.mpr hj)
  have h₃ := List.all_eq_true.mp h₂ k (List.mem_range.mpr hk)
  simp only [hb,decide_eq_true ho,Bool.and_self,if_true] at h₃
  exact of_decide_eq_true h₃

end FranklV22ShiftVertexWeights
#print axioms FranklV22ShiftVertexWeights.triple_weights
#print axioms FranklV22ShiftVertexWeights.actual_three_node_gap
