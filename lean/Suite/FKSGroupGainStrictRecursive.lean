import Suite.FKSGroupGainPlaneRecursive
import Suite.FKSGroupGainSaturatedInheritance

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5300000
attribute [local instance] Classical.propDecidable

theorem gain_basic_recursive_law_strict (hDetect : GainRankRigidityCertificate) :
    ∀ (V E : Type) [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
      (ed : E→Finset V) (x : E→ℝ) (xq : E→ℚ),
      (∀ e,(xq e:ℝ)=x e) →
      x∈(fracSet ed).extremePoints ℝ → (∀ e,0<x e) → (∀ e,2≤(ed e).card) →
      ∃ law,Law ed law ∧ (∀ e,noPlaneGainCoefficient (1/10^28) ed x e*x e≤marginal law e) ∧
        (∀ e,¬GainSupportedSaturatedPlane ed x e → edgeMass ed x e<marginal law e) := by
  classical
  let Goal (n : ℕ) := ∀ (V E : Type) [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
      (ed : E→Finset V) (x : E→ℝ) (xq : E→ℚ),
      Fintype.card E=n → (∀ e,(xq e:ℝ)=x e) →
      x∈(fracSet ed).extremePoints ℝ → (∀ e,0<x e) → (∀ e,2≤(ed e).card) →
      ∃ law,Law ed law ∧ (∀ e,noPlaneGainCoefficient (1/10^28) ed x e*x e≤marginal law e) ∧
        (∀ e,¬GainSupportedSaturatedPlane ed x e → edgeMass ed x e<marginal law e)
  have H (n : ℕ) : Goal n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V E _ _ _ _ ed x xq hCard hq hx hxp hr
      by_cases hE : Nonempty E
      · let e₀ := hE.some
        let v₀ := (Finset.card_pos.mp ((by decide : 0<2).trans_le (hr e₀))).choose
        have hne (e : E) : (ed e).Nonempty := Finset.card_pos.mp ((by decide : 0<2).trans_le (hr e))
        have hFeas : Feasible ed x := hx.1
        have hli := gain_basic_full_incidence_independent ed x hx hxp
        have hi : Function.Injective ed := by
          intro a b H
          exact hli.injective (by funext v; simp [incidence,H])
        by_cases hGap : gainResidualCliqueGap ed Finset.univ (edgeMass ed x) (1/10^6)
        · let N := max 5 (max (Fintype.card E) (Fintype.card V))
          have hN : 5≤N := le_max_left _ _
          have hNE : Fintype.card E≤N := (le_max_left _ _).trans (le_max_right _ _)
          have hNR (e : E) : 2 ≤ (ed e).card ∧ (ed e).card≤N :=
            ⟨hr e,(Finset.card_le_univ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
          let Y (e : E) : ℚ := (1+(1/10^28)/((ed e).card:ℚ)^3)*
            (1/((ed e).card-1+1/((ed e).card:ℚ)))*xq e
          have hY (e : E) : (Y e:ℝ)=gainRankOnlyTarget ed (edgeMass ed x) e := by
            simp [Y,gainRankOnlyTarget,edgeMass,discount,rankFactor,hq,Rat.cast_div,Rat.cast_add,Rat.cast_sub,
              Rat.cast_mul,Rat.cast_one,Rat.cast_pow,Rat.cast_natCast]
            <;> ring
          obtain ⟨I,Iinst,m,w,_,hM,hW,hW1,hMargs⟩ :=
            actual_rank_gain_reduced_sampler_closed ed x Y N hN e₀ v₀ hNE hNR hx hxp hi hli hFeas hY hGap
          letI := Iinst
          let p := pushWeights m (fun i=>(w i:ℝ))
          have hp : Law ed p := pushWeights_law ed m (fun i=>(w i:ℝ))
            (fun i=>by change (0:ℝ)≤(w i:ℝ); exact_mod_cast (hW i).le) (by change (∑ i,(w i:ℝ))=1; exact_mod_cast hW1) (fun i _=>hM i)
          have HM (e : E) : marginal p e=(Y e:ℝ) := by
            rw [pushWeights_marginal]
            change (∑ i,if e∈m i then (w i:ℝ) else 0)=(Y e:ℝ)
            rw [← hMargs e,Rat.cast_sum]
            exact Finset.sum_congr rfl (fun i _=>by by_cases H : e∈m i <;> simp [H])
          refine ⟨p,hp,?_,?_⟩
          · intro e
            rw [HM,hY,gainRankOnlyTarget,noPlaneGainCoefficient,edgeMass]
            split
            · ring_nf
              exact le_rfl
            · have Hω : 0≤(1/10^28:ℝ)/((ed e).card:ℝ)^3 := by positivity
              have H0 : 0≤discount (ed e).card*x e := mul_nonneg (sampling_discount_nonneg (hne e).card_pos) (hFeas.1 e)
              simpa only [mul_one] using le_mul_of_one_le_left H0 (show 1≤1+(1/10^28)/((ed e).card:ℝ)^3 by linarith only [Hω])
          · intro e _
            rw [HM,hY,gainRankOnlyTarget]
            have Hω : 0<(1/10^28:ℝ)/((ed e).card:ℝ)^3 :=
              div_pos (by norm_num) (pow_pos (by exact_mod_cast (hne e).card_pos) _)
            have H0 : 0<edgeMass ed x e := mul_pos (discount_pos_of_edge _ (hne e)) (hxp e)
            exact lt_mul_of_one_lt_left H0 (by linarith only [Hω])
        · obtain ⟨S,k,P,hK,hβ0,hβ⟩ := hDetect V E ed x hx hxp hr hGap
          have hS : S.Nonempty := Finset.card_pos.mp (by rw [(gain_plane_square ed S k P hK).1]; omega)
          have hk : 2≤k := hK ▸ P.two_le
          have hk0 : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
          have hLeak : (k:ℝ)*(rankFactor k-∑ e∈S,x e)<1 := by
            have H := mul_le_mul_of_nonneg_left hβ hk0.le
            rw [show (k:ℝ)*((64/10^6)/(k:ℝ))=(64/10^6:ℝ) by field_simp <;> ring] at H
            exact H.trans_lt (by norm_num)
          let X := {e : E // e∉S}
          let ec (e : X) := contractPlaneEdge ed S e.1
          let xc (e : X) := x e.1
          obtain ⟨hc,hrc⟩ := near_plane_contraction_preserves_basic ed x S k P hK hx hxp hr hLeak.le
          have hl : Fintype.card X<n := by
            rw [← hCard,Fintype.card_subtype_compl]
            simp only [Fintype.card_coe]
            have HAS := Finset.card_le_univ S
            have HS := hS.card_pos
            omega
          obtain ⟨p,hp,hMarg,hStrict⟩ := ih (Fintype.card X) hl (Option V) X ec xc (fun e=>xq e.1)
            rfl (fun e=>hq e.1) hc (fun e=>hxp e.1) hrc
          let y (e : E) := noPlaneGainCoefficient (1/10^28) ed x e*x e
          have hy (e : E) (_ : e∉S) : 0≤y e∧y e≤gainRankCoefficient (ed e).card*x e := by
            refine ⟨mul_nonneg (noPlaneGainCoefficient_bounds _ (by norm_num) (by norm_num) ed x e (hne e)).1 (hFeas.1 e),?_⟩
            unfold y noPlaneGainCoefficient gainRankCoefficient
            split
            · ring_nf
              exact le_rfl
            · have Hω : 0≤(1/10^28:ℝ)/((ed e).card:ℝ)^3 := by positivity
              have H0 : 0≤discount (ed e).card*x e := mul_nonneg (sampling_discount_nonneg (hne e).card_pos) (hFeas.1 e)
              rw [mul_one,mul_assoc]
              exact le_mul_of_one_le_left H0 (by linarith only [Hω])
          have hOutside (e : X) : y e.1≤marginal p e := by
            apply le_trans _ (hMarg e)
            apply mul_le_mul_of_nonneg_right _ (hFeas.1 e.1)
            have HD : discount (ed e.1).card≤discount (ec e).card :=
              sampling_discount_le ((contractPlaneEdge_nonempty ed S e.1 (hne e.1)).card_pos)
                (contractPlaneEdge_card_le ed S e.1)
            have hR : ((ec e).card:ℝ)^3≤((ed e.1).card:ℝ)^3 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast contractPlaneEdge_card_le ed S e.1) _
            have Hpos : 0<((ec e).card:ℝ)^3 := pow_pos (by exact_mod_cast (show 0<(ec e).card from (by decide : 0<2).trans_le (hrc e))) _
            have HE : (1/10^28:ℝ)/((ed e.1).card:ℝ)^3≤(1/10^28)/((ec e).card:ℝ)^3 :=
              div_le_div_of_nonneg_left (by norm_num) Hpos hR
            unfold noPlaneGainCoefficient
            by_cases HO : HasPositiveLiteralPlane ed x e.1
            · rw [if_neg (fun H=>H.2 HO),mul_one]
              exact HD.trans (le_mul_of_one_le_right (sampling_discount_nonneg ((by decide : 1≤2).trans (hrc e))) (by split <;> first | exact le_rfl | linarith only [div_nonneg (by norm_num : (0:ℝ)≤1/10^28) Hpos.le]))
            · have HC : ¬HasPositiveLiteralPlane ec xc e := fun J=>
                HO (gain_plane_inheritance_after_contraction ed x S k hFeas v₀ P hK hLeak hc hxp e J)
              rw [if_pos ⟨hr e.1,HO⟩,if_pos ⟨hrc e,HC⟩]
              exact mul_le_mul HD (add_le_add_left HE 1) (by positivity)
                (sampling_discount_nonneg ((by decide : 1≤2).trans (hrc e)))
          let target (e : E) := if he : e∉S then min (gainRankCoefficient (ed e).card*x e) (marginal p ⟨e,he⟩) else 0
          have hTarget (e : E) (he : e∉S) : 0≤target e ∧ target e≤gainRankCoefficient (ed e).card*x e := by
            unfold target
            rw [dif_pos he]
            have H0 : 0≤marginal p (⟨e,he⟩ : X) := by
              unfold marginal
              exact Finset.sum_nonneg (fun m _=>by split <;> simp [hp.1])
            exact ⟨le_min (mul_nonneg (gain_rank_coefficient_nonnegative (hne e).card_pos) (hFeas.1 e)) H0,min_le_left _ _⟩
          have hSel (e : X) : target e.1≤marginal p e := by unfold target; rw [dif_pos e.2]; exact min_le_right _ _
          have hLower (e : E) (he : e∉S) : y e≤target e := by
            unfold target
            rw [dif_pos he]
            exact le_min (hy e he).2 (hOutside ⟨e,he⟩)
          obtain ⟨r,hR,hO,hS'⟩ := gain_one_contraction_restore_selected_targets ed x S k hne hFeas hli P hK hβ0 hβ
            (fun e _=>hr e) target hTarget p hp hSel
          refine ⟨r,hR,?_,?_⟩
          · intro e
            by_cases hm : e∈S
            · have HL : HasPositiveLiteralPlane ed x e := ⟨S,hm,fun f _=>hxp f,k,⟨P⟩⟩
              rw [hS' e hm,noPlaneGainCoefficient,if_neg (fun H=>H.2 HL),mul_one]
              exact le_add_of_nonneg_right (div_nonneg hβ0 (by positivity))
            · exact (hLower e hm).trans_eq (hO e hm).symm
          · intro e he
            by_cases hm : e∈S
            · have Hβ : 0<rankFactor k-∑ j∈S,x j := by
                rcases hβ0.eq_or_lt with H|H
                · exact (he (gain_literal_plane_zero_deficit_saturated ed x S k P hK hFeas H.symm e hm)).elim
                · exact H
              rw [hS' e hm]
              exact lt_add_of_pos_right _ (div_pos Hβ (by positivity))
            · let e' : X := ⟨e,hm⟩
              have Hc : ¬GainSupportedSaturatedPlane ec xc e' :=
                fun J=>he (gain_saturated_plane_inheritance ed x S k hFeas v₀ P hK hLeak hc hxp e' J)
              have Horig : edgeMass ed x e≤edgeMass ec xc e' :=
                mul_le_mul_of_nonneg_right (sampling_discount_le ((by decide : 1≤2).trans (hrc e'))
                  (contractPlaneEdge_card_le ed S e)) (hFeas.1 e)
              have Hraised : edgeMass ed x e<gainRankCoefficient (ed e).card*x e := by
                have Hω : 0<(1/10^28:ℝ)/((ed e).card:ℝ)^3 :=
                  div_pos (by norm_num) (pow_pos (by exact_mod_cast (hne e).card_pos) _)
                have H0 : 0<edgeMass ed x e := mul_pos (discount_pos_of_edge _ (hne e)) (hxp e)
                change edgeMass ed x e<(1+(1/10^28)/((ed e).card:ℝ)^3)*discount (ed e).card*x e
                rw [mul_assoc]
                exact lt_mul_of_one_lt_left H0 (by linarith only [Hω])
              rw [hO e hm]
              unfold target
              rw [dif_pos hm]
              exact lt_min Hraised (Horig.trans_lt (hStrict e' Hc))
      · let p (m : Finset E) : ℝ := if m=∅ then 1 else 0
        refine ⟨p,⟨fun m=>by unfold p; split <;> norm_num,by simp [p],?_⟩,?_,?_⟩
        · intro m hm
          have H : m=∅ := by ext e; exact (hE ⟨e⟩).elim
          simp [H,Matching]
        · intro e
          exact (hE ⟨e⟩).elim
        · intro e _
          exact (hE ⟨e⟩).elim
  intro V E _ _ _ _ ed x xq hq hx hxp hr
  exact H (Fintype.card E) V E ed x xq rfl hq hx hxp hr

#print axioms gain_basic_recursive_law_strict
end
end FKS
