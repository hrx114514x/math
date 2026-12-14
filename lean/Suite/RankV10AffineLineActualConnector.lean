import Suite.RankV10SkewOldLinesEndpointGeometry
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2600000
/-- A correction line meeting two skew correction lines has genuine
distinct endpoints, nonzero direction coefficient, and every point on
it is expressed by the affine connector parameter. -/
theorem affine_line_through_skew_endpoints_is_actual_connector
    {A : Type*} [AddCommGroup A] [Module ℂ A] (u v x y o d : A)
    (hSkew : ∀ p q : ℂ, u+p • x≠v+q • y)
    (left : ∃ z, z∈affineLine (K:=ℂ) u x ∧ z∈affineLine (K:=ℂ) o d)
    (right : ∃ z, z∈affineLine (K:=ℂ) v y ∧ z∈affineLine (K:=ℂ) o d) :
    ∃ p q c : ℂ, c≠0 ∧ (v+q • y)-(u+p • x)=c • d ∧
      ∀ z∈affineLine (K:=ℂ) o d, ∃ t : ℂ, z=(u+p • x)+t • ((v+q • y)-(u+p • x)) := by
  obtain ⟨_,⟨p,rfl⟩,⟨s,hs⟩⟩ := left
  obtain ⟨_,⟨q,rfl⟩,⟨t,ht⟩⟩ := right
  have hst : t-s≠0 := by
    intro H
    apply hSkew p q
    rw [hs,ht,sub_eq_zero.mp H]
  have hD : (v+q • y)-(u+p • x)=(t-s) • d := by rw [ht,hs,sub_smul]; abel
  refine ⟨p,q,t-s,hst,hD,?_⟩
  rintro z ⟨w,rfl⟩
  refine ⟨(w-s)/(t-s),?_⟩
  rw [hD,hs,smul_smul,div_mul_cancel₀ _ hst,sub_smul]
  abel
#print axioms affine_line_through_skew_endpoints_is_actual_connector

/-- Nonparallel projective connector directions force distinct endpoint
pairs. -/
theorem skew_connector_endpoint_pair_injective
    {A K : Type*} [AddCommGroup A] [Module ℂ A]
    (u v x y : A) (p q c : K → ℂ) (d : K → A)
    (hC : ∀ k,c k≠0) (hD : ∀ k, (v+q k • y)-(u+p k • x)=c k • d k)
    (hIndependent : ∀ i j, i≠j → LinearIndependent ℂ (![d i,d j] : Fin 2 → A)) :
    Function.Injective (fun k => (q k,p k)) := by
  intro i j H
  by_cases h : i=j
  · exact h
  have hq : q i=q j := congrArg Prod.fst H
  have hp : p i=p j := congrArg Prod.snd H
  have he : c i • d i=c j • d j := by rw [←hD,←hD,hq,hp]
  have h0 := (LinearIndependent.pair_iff.mp (hIndependent i j h)) (c i) (-c j)
    (by rw [neg_smul,he,add_neg_cancel])
  exact (hC i h0.1).elim
#print axioms skew_connector_endpoint_pair_injective
end PPTRank
