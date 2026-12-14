import Suite.FKSSamplingB6CycleOffer

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def SamplingJSingle (ed : E → Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) : Prop :=
  ∃ f g,leftMatchingComponent ed a b C={f} ∧ rightMatchingComponent ed a b C={g} ∧
    (3 ≤ (ed f).card∧3 ≤ (ed g).card) ∧ (ed f).card≠(ed g).card ∧
    ((ed f).card ≤ 4∨(ed g).card ≤ 4)

theorem sampling_component_links_card_le_bipartite (ed : E → Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) :
    (actualComponentLinks ed a b C).card ≤ 
      (leftMatchingComponent ed a b C).card*(rightMatchingComponent ed a b C).card := by
  rw [actualComponentLinks_card]
  unfold componentLinks
  exact (Finset.card_filter_le _ _).trans (Finset.card_product _ _).le

theorem sampling_J_single_actual_size (ed : E → Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) (H : SamplingJSingle ed a b C) :
    (actualComponentVertices ed a b C).card=2 := by
  obtain ⟨f,g,hL,hR,_⟩ := H
  simp only [sampling_component_card_side_sum,hL,hR,Finset.card_singleton]

theorem sampling_B4_actual_size_and_links (ed : E → Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) (H : SamplingB4StructuralShape ed a b C) :
    (actualComponentVertices ed a b C).card=4 ∧ (actualComponentLinks ed a b C).card=3 := by
  classical
  let l := leftMatchingComponent ed a b C
  let r := rightMatchingComponent ed a b C
  rcases H with ⟨f,hf,_,hR,hAll⟩|⟨f,hf,_,hL,hAll⟩
  · change l={f} at hf
    change r.card=3 at hR
    have HE : componentLinks ed l r=l.product r := by
      unfold componentLinks
      refine Finset.filter_true_of_mem (fun j hj=>?_ )
      have hp := Finset.mem_product.mp hj
      have F : j.1=f := Finset.mem_singleton.mp (hf ▸ hp.1)
      exact F.symm ▸ (hAll _ hp.2).2
    have hV := sampling_component_card_side_sum ed a b C
    change (actualComponentVertices ed a b C).card=l.card+r.card at hV
    have hD := actualComponentLinks_card ed a b C
    change (actualComponentLinks ed a b C).card=(componentLinks ed l r).card at hD
    have HP : (l.product r).card=l.card*r.card := Finset.card_product _ _
    rw [HE,HP] at hD
    simp only [hf,hR,Finset.card_singleton,one_mul] at hV hD
    exact ⟨hV,hD⟩
  · change r={f} at hf
    change l.card=3 at hL
    have HE : componentLinks ed l r=l.product r := by
      unfold componentLinks
      refine Finset.filter_true_of_mem (fun j hj=>?_ )
      have hp := Finset.mem_product.mp hj
      have F : j.2=f := Finset.mem_singleton.mp (hf ▸ hp.2)
      have hM := (hAll _ hp.1).2
      rwa [F,Finset.inter_comm]
    have hV := sampling_component_card_side_sum ed a b C
    change (actualComponentVertices ed a b C).card=l.card+r.card at hV
    have hD := actualComponentLinks_card ed a b C
    change (actualComponentLinks ed a b C).card=(componentLinks ed l r).card at hD
    have HP : (l.product r).card=l.card*r.card := Finset.card_product _ _
    rw [HE,HP] at hD
    simp only [hf,hL,Finset.card_singleton,mul_one] at hV hD
    exact ⟨hV,hD⟩

theorem sampling_B6_actual_size_and_links (ed : E → Finset V) (h : E → ℝ) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) (H : SamplingB6PossibleZeroShape ed h a b C) :
    (actualComponentVertices ed a b C).card=6 ∧ (actualComponentLinks ed a b C).card=5 := by
  obtain ⟨hL,hR,hD,_⟩ := H
  exact ⟨by rw [sampling_component_card_side_sum,hL,hR],hD⟩

theorem sampling_boundary_component_nu_cap (ed : E → Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b)
    (h₁ : 3 ≤ (actualComponentVertices ed a b C).card)
    (h₂ : (actualComponentVertices ed a b C).card ≤ 6) :
    2*((actualComponentLinks ed a b C).card:ℝ)-(actualComponentVertices ed a b C).card ≤ 12 := by
  let l := (leftMatchingComponent ed a b C).card
  let r := (rightMatchingComponent ed a b C).card
  let v := (actualComponentVertices ed a b C).card
  let d := (actualComponentLinks ed a b C).card
  have hV : (v:ℝ)=(l:ℝ)+(r:ℝ) := by exact_mod_cast sampling_component_card_side_sum ed a b C
  have hD : (d:ℝ) ≤ (l:ℝ)*(r:ℝ) := by exact_mod_cast sampling_component_links_card_le_bipartite ed a b C
  have Hv : (3:ℝ) ≤ v ∧ (v:ℝ) ≤ 6 := by exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  have Hp := mul_nonneg (show 0 ≤ 6-(v:ℝ) by linarith only [Hv.2])
    (show 0 ≤ (v:ℝ)+4 by linarith only [Hv.1])
  rw [hV] at Hp
  change 2*(d:ℝ)-(v:ℝ) ≤ 12
  nlinarith only [Hp,hD,sq_nonneg ((l:ℝ)-(r:ℝ)),hV]

#print axioms sampling_B4_actual_size_and_links
#print axioms sampling_B6_actual_size_and_links
#print axioms sampling_boundary_component_nu_cap
end
end FKS
