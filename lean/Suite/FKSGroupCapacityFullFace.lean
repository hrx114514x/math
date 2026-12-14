import Suite.FKSGroupCapacityResidual

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def capacityFixedSlice (ed : E→Finset V) (b : V→ℕ) (P : E→Prop) (x : E→ℝ) : Set (E→ℝ) :=
  {p∈CapacityLawHull ed b | ∀ e,¬P e→p e=x e}

theorem capacity_hull_coordinate_bounds (ed : E→Finset V) (b : V→ℕ)
    (p : E→ℝ) (hp : p∈CapacityLawHull ed b) (e : E) :
    0≤p e ∧ p e≤1 := by
  classical
  obtain ⟨q,hq,hp⟩ := hp
  rw [← hp]
  unfold marginal
  refine ⟨Finset.sum_nonneg (fun m _ => by split <;> simp [hq.1]),?_⟩
  rw [← hq.2.1]
  apply Finset.sum_le_sum
  intro m _
  split
  · rfl
  · exact hq.1 m

theorem capacity_fixed_slice_extreme (ed : E→Finset V) (b : V→ℕ)
    (P : E→Prop) (x : E→ℝ) (hbin : ∀ e,¬P e→x e=0 ∨ x e=1) :
    IsExtreme ℝ (CapacityLawHull ed b) (capacityFixedSlice ed b P x) := by
  classical
  refine ⟨fun p hp => hp.1,?_⟩
  rintro p hp q hq z hz ⟨a,c,ha,hc,hac,H⟩
  have hEq (e : E) (he : ¬P e) : p e=x e ∧ q e=x e := by
    have hpB := capacity_hull_coordinate_bounds ed b p hp e
    have hqB := capacity_hull_coordinate_bounds ed b q hq e
    have HS : a*p e+c*q e=x e := (congrFun H e).trans (hz.2 e he)
    have Hmul : a*(1:ℝ)+c*1=1 := by linarith only [hac]
    rcases hbin e he with h0|h1
    · rw [h0] at HS ⊢
      have Hp0 := mul_nonneg ha.le hpB.1
      have Hq0 := mul_nonneg hc.le hqB.1
      have hP : a*p e=0 := by linarith only [Hp0,Hq0,HS]
      have hQ : c*q e=0 := by linarith only [Hp0,Hq0,HS]
      exact ⟨(mul_eq_zero.mp hP).resolve_left ha.ne',(mul_eq_zero.mp hQ).resolve_left hc.ne'⟩
    · rw [h1] at HS ⊢
      have Hp1 := mul_le_mul_of_nonneg_left hpB.2 ha.le
      have Hq1 := mul_le_mul_of_nonneg_left hqB.2 hc.le
      have hP : a*p e=a*1 := by linarith only [HS,Hp1,Hq1,Hmul]
      have hQ : c*q e=c*1 := by linarith only [HS,Hp1,Hq1,Hmul]
      exact ⟨mul_left_cancel₀ ha.ne' hP,mul_left_cancel₀ hc.ne' hQ⟩
  exact ⟨⟨hp,fun e he => (hEq e he).1⟩,⟨hq,fun e he => (hEq e he).2⟩⟩

def capacityPrescribedFullFace (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ) : Set (E→ℝ) :=
  {p∈capacityFixedSlice ed b (capacityResidualKeep ed x) x |
    (fun e : CapacityResidualLabel ed x => p e.1)∈
      capacityPrescribedFace (fun e : CapacityResidualLabel ed x => ed e.1)
        (capacityResidualBound ed b x) (fun e => x e.1)}

/-- Full integer-capacity face theorem, with zero labels frozen and
only the value-one singleton labels forced. This is the genuine
smallest extreme subset of the full marginal polytope. -/
theorem general_integer_capacity_FKS_minimal_face
    (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hx : CapacityFeasible ed b x) :
    IsExtreme ℝ (CapacityLawHull ed b) (capacityPrescribedFullFace ed b x) ∧
    edgeMass ed x∈capacityPrescribedFullFace ed b x ∧
    ∀ F : Set (E→ℝ),IsExtreme ℝ (CapacityLawHull ed b) F→edgeMass ed x∈F→
      capacityPrescribedFullFace ed b x⊆F := by
  classical
  let P := capacityResidualKeep ed x
  let X := CapacityResidualLabel ed x
  let Dx (e : X) := ed e.1
  let xx (e : X) := x e.1
  let bb := capacityResidualBound ed b x
  let Ffix := capacityFixedSlice ed b P x
  let rr (p : E→ℝ) (e : X) := p e.1
  let ext (y : X→ℝ) := capacityExtendVec P x y
  let y := edgeMass ed x
  have hbin (e : E) (h : ¬P e) : x e=0 ∨ x e=1 :=
    (capacityResidual_outside_binary ed x (fun e => (hx.1 e).1) e h).imp_right And.right
  have hfix : IsExtreme ℝ (CapacityLawHull ed b) Ffix :=
    capacity_fixed_slice_extreme ed b P x hbin
  have Hext (p : E→ℝ) (hp : p∈Ffix) : ext (rr p)=p := by
    funext e
    by_cases HE : P e
    · simp [ext,rr,capacityExtendVec,HE]
    · rw [show ext (rr p) e=x e by simp [ext,capacityExtendVec,HE]]
      exact (hp.2 e HE).symm
  have HrH (p : E→ℝ) (hp : p∈Ffix) : rr p∈CapacityLawHull Dx bb := by
    apply (capacityResidual_hull_iff ed b x hx (rr p)).mpr
    change ext (rr p)∈CapacityLawHull ed b
    rw [Hext p hp]
    exact hp.1
  have HY : ext (edgeMass Dx xx)=y :=
    capacityResidual_target_extension ed x (fun e => (hx.1 e).1)
  have hFixedY : y∈Ffix := by
    refine ⟨general_integer_capacity_FKS ed b x hne hx,?_⟩
    intro e he
    have HH := congrFun HY e
    change ext (edgeMass Dx xx) e=y e at HH
    rw [show ext (edgeMass Dx xx) e=x e by simp [ext,capacityExtendVec,he]] at HH
    exact HH.symm
  have hRes := capacity_prescribedFace_minimal_residual Dx bb xx
    (fun e => hne e.1) (capacityResidual_feasible ed b x hx) (fun e => e.2.1)
    (fun e HE => lt_of_le_of_ne (hx.1 e.1).2 (fun EQ => e.2.2 ⟨HE,EQ⟩))
  refine ⟨?_,⟨hFixedY,hRes.2.1⟩,?_⟩
  · refine ⟨fun p hp => hp.1.1,?_⟩
    rintro p hp q hq z hz ⟨a,c,ha,hc,hac,HS⟩
    have ⟨hP,hQ⟩ := hfix.2 hp hq hz.1 ⟨a,c,ha,hc,hac,HS⟩
    have hSeg : rr z∈openSegment ℝ (rr p) (rr q) := by
      refine ⟨a,c,ha,hc,hac,?_⟩
      funext e
      exact congrFun HS e.1
    have ⟨hRP,hRQ⟩ := hRes.1.2 (HrH p hP) (HrH q hQ) hz.2 hSeg
    exact ⟨⟨hP,hRP⟩,⟨hQ,hRQ⟩⟩
  · intro F hF hy p hp
    obtain ⟨q,hq,hSeg⟩ := capacity_prescribed_reverse_open_segment Dx bb xx (fun e => hne e.1)
      (capacityResidual_feasible ed b x hx) (fun e => e.2.1)
      (fun e HE => lt_of_le_of_ne (hx.1 e.1).2 (fun EQ => e.2.2 ⟨HE,EQ⟩)) (rr p) hp.2
    have hLift : y∈openSegment ℝ p (ext q) := by
      obtain ⟨a,c,ha,hc,hac,HS⟩ := hSeg
      refine ⟨a,c,ha,hc,hac,?_⟩
      funext e
      by_cases HE : P e
      · have H := congrFun HS (⟨e,HE⟩ : X)
        simpa [ext,rr,capacityExtendVec,HE,Dx,xx,y,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using H
      · have HP := hp.1.2 e HE
        have HZ := hFixedY.2 e HE
        change a*p e+c*ext q e=y e
        rw [HP,HZ,show ext q e=x e by simp [ext,capacityExtendVec,HE],← add_mul,hac,one_mul]
    exact (hF.2 hp.1.1 ((capacityResidual_hull_iff ed b x hx q).mp hq) hy hLift).1

#print axioms general_integer_capacity_FKS_minimal_face
end
end FKS
