import Suite.FranklHeldOrientationPosteriorTC

namespace FranklHeldOrientationJointResidue
open Real Finset FranklV22YZEndpointGibbs FranklV22YZReceiptFuture
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorS4ConditionalInfo FranklV22YZExteriorReturnedPoolProjection
open Classical
noncomputable section
set_option maxHeartbeats 2500000
local notation "hc" => FranklV22YZReceiptFuture.cond
variable {Ω I S T : Type*} [Fintype Ω] [Fintype I] [Fintype S] [Fintype T]
  [DecidableEq I] [DecidableEq S] [DecidableEq T]

def localCondProduct (p : Ω→ℝ) (d : Ω) (G : Ω→I→S) (U : Ω→I→T)
    (u : I→T) (g : I→S) : ℝ :=
  ∏ i,categoryLaw p (fun z=>U z i) d (fun z=>G z i) (u i) (g i)

def jointResidue (p : Ω→ℝ) (d : Ω) (G : Ω→I→S) (U : Ω→I→T) : ℝ :=
  ∑ u,commonMass p U u*KL (categoryLaw p U d G u) (localCondProduct p d G U u)

theorem positive_observed_category (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    {A B : Type*} [Fintype A] [Fintype B] (o : Ω→A) (d : Ω) (f : Ω→B) (z : Ω)
    (Z : 0<p z) : 0<categoryLaw p o d f (o z) (f z) := by
  have T := common_receipt_mass_positive_of_witness p p0 o z Z
  have L := (common_law_exact_factor p o d p0 p1).2.2.2.2.1 (o z) z
  rw [show commonJoint p o (o z) z=p z by simp [commonJoint]] at L
  have H : 0<commonLaw p o d (o z) z := by
    have M : 0<commonMass p o (o z)*commonLaw p o d (o z) z := by rw [L]; exact Z
    exact (mul_pos_iff.mp M).resolve_right (fun N=>not_lt_of_ge T.le N.1) |>.2
  exact (categoryLaw_positive_iff p p0 p1 o d f (o z) (f z)).2 ⟨z,rfl,H⟩

theorem joint_residue_entropy_identity (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (d : Ω) (G : Ω→I→S) (U : Ω→I→T) :
    jointResidue p d G U=(∑ i,hc p (fun z=>G z i) (fun z=>U z i))-hc p G U := by
  let P := categoryLaw p U d G
  let Q := localCondProduct p d G U
  let f (u : I→T) (g : I→S) := log (P u g)-log (Q u g)
  have J (u : I→T) : (∑ g,P u g*f u g)=
      ∑ z,commonLaw p U d u z*f u (G z) := by
    unfold P categoryLaw oneReturnEvent
    simp_rw [sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    simp
  have M (u : I→T) : commonMass p U u*(∑ g,P u g*f u g)=
      ∑ z,commonJoint p U u z*f u (G z) := by
    rw [J,mul_sum]
    apply sum_congr rfl
    intro z _
    rw [←mul_assoc,(common_law_exact_factor p U d p0 p1).2.2.2.2.1]
  change (∑ u,commonMass p U u*(∑ g,P u g*f u g))=_
  simp_rw [M]
  rw [sum_comm]
  have B (z : Ω) : (∑ u,commonJoint p U u z*f u (G z))=p z*f (U z) (G z) := by
    rw [sum_eq_single (U z)]
    · simp [commonJoint]
    · intro u _ D
      simp [commonJoint,D.symm]
    · simp
  simp_rw [B,f,P,mul_sub,sum_sub_distrib]
  change E p _-E p _=_
  rw [expected_log_conditional_forecast p p0 p1 U d G]
  have EQ : E p (fun z=>log (Q (U z) (G z))) =
      ∑ i,E p (fun z=>log (categoryLaw p (fun x=>U x i) d (fun x=>G x i) (U z i) (G z i))) := by
    unfold E
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [←mul_sum]
    rcases eq_or_lt_of_le (p0 z) with Z|Z
    · simp [←Z]
    · congr 1
      unfold Q localCondProduct
      dsimp only
      rw [log_prod]
      intro i _
      exact (positive_observed_category p p0 p1 (fun x=>U x i) d (fun x=>G x i) z Z).ne'
  rw [EQ]
  simp_rw [expected_log_conditional_forecast p p0 p1]
  rw [sum_neg_distrib]
  ring

def productJoint (p : Ω→ℝ) (G : Ω→I→S) (U : Ω→I→T) (z : (I→S)×(I→T)) : ℝ :=
  ∏ i,push (pair (fun x=>U x i) (fun x=>G x i)) p (z.2 i,z.1 i)

theorem product_joint_reference_conditional (p : Ω→ℝ) (p0 : ∀ z,0≤p z)
    (p1 : ∑ z,p z=1) (d : Ω) (G : Ω→I→S) (U : Ω→I→T)
    (df : (I→S)×(I→T)) (u : I→T) (Hu : 0<commonMass p U u) (g : I→S) :
    commonLaw (productJoint p G U) Prod.snd df u (g,u)=localCondProduct p d G U u g := by
  classical
  let A (i : I) := commonMass p (fun z=>U z i) (u i)
  let P := productJoint p G U
  let Q := localCondProduct p d G U u
  have E (g : I→S) (i : I) :
      push (pair (fun z=>U z i) (fun z=>G z i)) p (u i,g i) =
        A i*categoryLaw p (fun z=>U z i) d (fun z=>G z i) (u i) (g i) := by
    unfold A categoryLaw oneReturnEvent push
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro z _
    by_cases Ux : U z i=u i <;> by_cases Gx : G z i=g i <;>
      simp only [pair,Prod.mk.injEq,Ux,Gx,true_and,false_and, and_false, if_true,if_false,mul_zero]
    all_goals try rw [(common_law_exact_factor p (fun z=>U z i) d p0 p1).2.2.2.2.1]
    all_goals simp [commonJoint,Ux,Gx]
  have F (g' : I→S) : P (g',u)=(∏ i,A i)*Q g' := by
    unfold P productJoint Q localCondProduct
    simp_rw [E]
    rw [prod_mul_distrib]
  have N (i) : 0<A i := by
    have W : ∃ z,U z=u ∧ 0<p z := by
      by_contra! H
      have C : commonMass p U u≤0 := by
        unfold commonMass commonJoint
        apply sum_nonpos
        intro z _
        by_cases V : U z=u
        · simpa [V] using H z V
        · simp [V]
      exact (not_lt_of_ge C) Hu
    obtain ⟨z,hz,Z⟩ := W
    change 0<commonMass p (fun z=>U z i) (u i)
    rw [←congrFun hz i]
    exact common_receipt_mass_positive_of_witness p p0 (fun z=>U z i) z Z
  have N' : 0<∏ i,A i := prod_pos (fun i _=>N i)
  have Qt : ∑ g',Q g'=1 := by
    unfold Q localCondProduct
    rw [←Fintype.prod_sum]
    simp_rw [categoryLaw_normalized p p0 p1]
    simp
  have S : commonMass P Prod.snd u = ∏ i,A i := by
    unfold commonMass commonJoint
    rw [Fintype.sum_prod_type]
    have X (g' : I→S) :
        (∑ u' : I→T,@ite ℝ ((g',u').2=u) (Classical.propDecidable _) (P (g',u')) 0)=P (g',u) := by
      rw [sum_eq_single u]
      · simp
      · intro v _ h
        simp [h]
      · simp
    simp_rw [X,F]
    rw [←mul_sum,Qt,mul_one]
  change commonLaw P Prod.snd df u (g,u)=Q g
  rw [commonLaw,if_neg (show commonMass P Prod.snd u≠0 by rw [S]; exact N'.ne')]
  have V : commonJoint P Prod.snd u (g,u)=P (g,u) := by simp [commonJoint]
  rw [V,S,F,mul_div_cancel_left₀ _ N'.ne']

theorem joint_residue_uses_true_joint_product_reference (p : Ω→ℝ) (p0 : ∀ z,0≤p z)
    (p1 : ∑ z,p z=1) (d : Ω) (G : Ω→I→S) (U : Ω→I→T)
    (df : (I→S)×(I→T)) :
    jointResidue p d G U = ∑ u,commonMass p U u*
      KL (categoryLaw p U d G u) (fun g=>commonLaw (productJoint p G U) Prod.snd df u (g,u)) := by
  unfold jointResidue
  apply sum_congr rfl
  intro u _
  have M := (common_law_exact_factor p U d p0 p1).1 u
  rcases eq_or_lt_of_le M with Z|Z
  · simp [←Z]
  · congr 2
    funext g
    exact (product_joint_reference_conditional p p0 p1 d G U df u Z g).symm

end
end FranklHeldOrientationJointResidue
#print axioms FranklHeldOrientationJointResidue.joint_residue_entropy_identity
#print axioms FranklHeldOrientationJointResidue.joint_residue_uses_true_joint_product_reference
