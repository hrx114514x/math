import Suite.FKSGroupGainCliqueExcess
import Suite.FKSGroupGainInternalReserve

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Removing any set of rank-two labels from the original clique reduces
its excess by at most two thirds of their mass. -/
theorem gain_reserved_clique_two_deletion_excess (ed : E→Finset V) (x : E→ℝ) (drop : Finset E)
    (hx : Feasible ed x) (hdrop : ∀ e∈drop,(ed e).card=2)
    (Hcl : ∀ e f,(ed e∩ed f).Nonempty) :
    let x' (e : E) := if e∈drop then 0 else x e
    gainReservedCliqueCost ed x-(1-(∑ e,edgeMass ed x e))/3≤
      gainReservedCliqueCost ed x'-(1-(∑ e,edgeMass ed x' e))/3+
        (2/3)*(∑ e∈drop,edgeMass ed x e) := by
  classical
  dsimp only
  let high (e : E) := e∉drop
  let x' (e : E) := if high e then x e else 0
  let W := ∑ e∈drop,edgeMass ed x e
  have Hd : Finset.univ.filter (fun e : E => e∈drop)=drop := by ext e; simp
  have hMass : (∑ e,edgeMass ed x e)=(∑ e,edgeMass ed x' e)+W := by
    unfold W
    rw [← Hd]
    simp only [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : high e
    · have HH : e∉drop := H
      simp [edgeMass,x',H,HH]
    · have HH : e∈drop := not_not.mp H
      simp [edgeMass,x',H,HH]
  have hLin : (∑ e,gainCliqueLinear ed x e)=
      (∑ e,gainCliqueLinear ed x' e)+(1/3)*W := by
    unfold W
    rw [← Hd,Finset.mul_sum]
    simp only [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : high e
    · have HH : e∉drop := H
      simp [gainCliqueLinear,edgeMass,x',H,HH]
    · have HH : e∈drop := not_not.mp H
      norm_num [gainCliqueLinear,edgeMass,x',H,HH,hdrop e HH,discount,rankFactor]
  let P (a b : E) := gainCliquePair ed x a b+
    (gainStaticRankReserve (ed a).card (ed b).card/2)*edgeMass ed x a*edgeMass ed x b
  let P' (a b : E) := gainCliquePair ed x' a b+
    (gainStaticRankReserve (ed a).card (ed b).card/2)*edgeMass ed x' a*edgeMass ed x' b
  have HN (e f : E) : P e f≤0 := by
    have Hm (g : E) : 1≤(ed g).card :=
      ((Hcl g g).mono Finset.inter_subset_left).card_pos
    have Hov : 1≤overlap ed e f := by
      unfold overlap
      exact_mod_cast (Hcl e f).card_pos
    have HE (a b : E) : overlapTerm ed x a b =
        (discount (ed a).card/discount (ed b).card)*
          (overlap ed a b*(edgeMass ed x a*edgeMass ed x b)) := by
      have hG : discount (ed b).card ≠ 0 :=
        (div_pos one_pos (rankFactor_pos (Hm b))).ne'
      unfold overlapTerm edgeMass
      field_simp [hG]
      <;> ring
    have HS : overlap ed f e=overlap ed e f := by simp [overlap,Finset.inter_comm]
    have Hphi := rankExcess_nonneg (Hm e) (Hm f)
    have HR : gainStaticRankReserve (ed e).card (ed f).card≤rankExcess (ed e).card (ed f).card := by
      unfold gainStaticRankReserve
      split
      · exact max_le (by linarith) Hphi
      · exact le_rfl
    have Hc : (2-(2+rankExcess (ed e).card (ed f).card)*overlap ed e f+
        gainStaticRankReserve (ed e).card (ed f).card)≤0 := by
      nlinarith only [HR,mul_nonneg (show 0≤2+rankExcess (ed e).card (ed f).card by linarith)
        (sub_nonneg.mpr Hov)]
    have Hpoint : P e f =
      ((2-(2+rankExcess (ed e).card (ed f).card)*overlap ed e f+
        gainStaticRankReserve (ed e).card (ed f).card)* (edgeMass ed x e*edgeMass ed x f))/2 := by
      simp only [P,gainCliquePair,meetingTerm,if_pos (Hcl e f),if_pos (Hcl f e),HE,HS,rankExcess]
      ring
    rw [Hpoint]
    have hy (g : E) : 0≤edgeMass ed x g :=
      mul_nonneg (star_discount_nonneg (Hm g)) (hx.1 g)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg Hc (mul_nonneg (hy e) (hy f))) (by norm_num)
  have HP : (∑ e,∑ f,P e f)≤∑ e,∑ f,P' e f := by
    apply Finset.sum_le_sum
    intro e _
    apply Finset.sum_le_sum
    intro f _
    by_cases HE : high e <;> by_cases HF : high f
    · simp [P,P',gainCliquePair,meetingTerm,overlapTerm,edgeMass,x',HE,HF]
    · have HZ : P' e f=0 := by
        simp [P',gainCliquePair,meetingTerm,overlapTerm,edgeMass,x',HF,Hcl]
      rw [HZ]
      exact HN e f
    · have HZ : P' e f=0 := by
        simp [P',gainCliquePair,meetingTerm,overlapTerm,edgeMass,x',HE,Hcl]
      rw [HZ]
      exact HN e f
    · have HZ : P' e f=0 := by
        simp [P',gainCliquePair,meetingTerm,overlapTerm,edgeMass,x',HE,Hcl]
      rw [HZ]
      exact HN e f
  have HE : (fun e => if e∈drop then (0:ℝ) else x e)=x' := by
    funext e
    by_cases h : e∈drop <;> simp [x',high,h]
  rw [HE]
  unfold gainReservedCliqueCost
  rw [cliqueCost_symmetrize,cliqueCost_symmetrize,hLin,hMass]
  change _≤_+(2/3)*W
  simp only [P,P',Finset.sum_add_distrib] at HP
  change (∑ e,∑ f,gainCliquePair ed x e f)+gainInternalReserve ed x≤
    (∑ e,∑ f,gainCliquePair ed x' e f)+gainInternalReserve ed x' at HP
  linarith only [HP]

#print axioms gain_reserved_clique_two_deletion_excess
end
end FKS
