import Suite.MatroidV22PrivateAnchorCounts
import Suite.MatroidV22PrivateSlotBucket
import Suite.MatroidV22PrivateOverlapMoment

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {V E C : Type} [Fintype V] [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- Private slots §3, Eq. (2) for the genuine weighted clique, with
a selected anchor, literal bucket choices, and exact overlap count. -/
theorem private_actual_clique_slack_bound
    (A : Finset E) (ed : E → Finset V) (x : E → ℝ) (hx : ∀ e∈A,0≤x e)
    (color : V → C) (hColor : ∀ a∈A,Set.InjOn color (↑(ed a) : Set V))
    (f : E) (hf : f∈A) (hFull : ∀ v,∃ o∈ed f,color o=color v)
    (hMeet : ∀ a∈A,∀ b∈A,(ed a∩ed b).Nonempty)
    (d η : ℝ) (hd : 0<d)
    (hK : ∀ a∈A,((ed a).card:ℝ)=d+1)
    (hW : rankLoad x A=d-η)
    (hP : ∀ v,rankLoad x (A.filter (fun a => v∈ed a))≤1) :
    (∑ a∈A,x a*(∑ v∈ed a,(1-rankLoad x (A.filter (fun a => v∈ed a))))) ≤
      ((d+1)/d)*(rankLoad x A*η+1) := by
  classical
  let W := rankLoad x A
  let p (v : V) := rankLoad x (A.filter (fun a => v∈ed a))
  let Q (v : V) := ∑ a∈A.filter (fun a => v∈ed a),(x a)^2
  let M := ∑ a∈A,∑ b∈A.erase a,x a*x b*(((ed a∩ed b).card:ℝ)-1)
  let β (v : V) (a : E) : V :=
    if ha : a∈A then Classical.choose (hMeet a ha f hf) else v
  have hβ (v : V) (a : E) (ha : a∈A) : β v a∈ed a∩ed f := by
    simp only [β,dif_pos ha]
    exact Classical.choose_spec (hMeet a ha f hf)
  let J (v : V) (a b : E) := v∉ed f ∧ v∈ed a ∧ v∈ed b ∧ β v a=β v b
  let bill (v : V) := ∑ a∈A,∑ b∈A.erase a,if J v a b then x a*x b else 0
  have hLocal (v : V) (hv : v∉ed f) : p v^2/d-Q v≤bill v := by
    let T := A.filter (fun a => v∈ed a)
    let B := (ed f).filter (fun u => color u≠color v)
    have hCardB : ((B.card:ℝ)+1)=d+1 := by
      have hCard : B.card+1=(ed f).card := by
        by_cases hv' : v∈ed f
        · exact (hv hv').elim
        · obtain ⟨o,ho,hc⟩ := hFull v
          have hEq : B=(ed f).erase o := by
            ext e
            simp only [B,Finset.mem_filter,Finset.mem_erase]
            constructor
            · rintro ⟨he,hn⟩
              exact ⟨fun e => hn (e.symm ▸ hc),he⟩
            · rintro ⟨hn,he⟩
              exact ⟨he,fun h => hn (hColor f hf he ho (h.trans hc.symm))⟩
          rw [hEq,Finset.card_erase_of_mem ho]
          have hPos := Finset.card_pos.mpr ⟨o,ho⟩
          omega
      exact (by exact_mod_cast hCard : (B.card:ℝ)+1=(ed f).card).trans (hK f hf)
    have hMaps (a : E) (ha : a∈T) : β v a∈B := by
      obtain ⟨ha,hA⟩ := Finset.mem_filter.mp ha
      exact (private_anchor_excluding_color_choices ed color f a v (hColor f hf) (hColor a ha)
        (hFull v) hv hA).1 (hβ v a ha)
    have hh := private_anchor_slot_bucket_bound T B (β v) hMaps x d hd (by linarith only [hCardB])
    have hBill : (∑ a∈T,∑ b∈T.erase a,if β v a=β v b then x a*x b else 0)=bill v := by
      unfold bill T
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hAV : v∈ed a
      · rw [if_pos hAV]
        rw [show (A.filter (fun a => v∈ed a)).erase a=(A.erase a).filter (fun e => v∈ed e) by
          ext e; simp only [Finset.mem_filter,Finset.mem_erase]; tauto,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : v∈ed b <;> simp [J,hv,hAV,hb]
      · simp [J,hv,hAV]
    rw [hBill] at hh
    exact hh
  have hInside (v : V) (hv : v∈ed f) : p v^2/d-Q v≤1/d := by
    have hp0 : 0≤p v := Finset.sum_nonneg (fun e he => hx e (Finset.mem_filter.mp he).1)
    have hp1 : p v≤1 := hP v
    have hq0 : 0≤Q v := Finset.sum_nonneg (fun a _ => sq_nonneg _)
    have hh := div_le_div_of_nonneg_right (pow_le_pow_left₀ hp0 hp1 2) hd.le
    norm_num only [one_pow] at hh
    linarith only [hh,hq0]
  have hBillSum : (∑ v : V,bill v)≤M := by
    unfold bill M
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro a ha
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro b hb
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    have hB := (Finset.mem_erase.mp hb).2
    have hPair := private_outside_anchor_pair_count ed f a b (Finset.univ : Finset V) β
      (fun v _ _ => ⟨fun _ => hβ v a ha,fun _ => hβ v b hB⟩)
    rcases hPair with hPair|hDis
    · exact mul_le_mul_of_nonneg_left hPair (mul_nonneg (hx a ha) (hx b hB))
    · obtain ⟨v,hv⟩ := hMeet a ha b hB
      exact ((Finset.disjoint_left.mp hDis) (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2).elim
  have hTot : (∑ v : V,(p v^2/d-Q v)) ≤ (d+1)/d+M := by
    have hTerm (v : V) : p v^2/d-Q v≤(if v∈ed f then 1/d else 0)+bill v := by
      by_cases hv : v∈ed f
      · simpa [hv,bill,J] using hInside v hv
      · simpa [hv] using hLocal v hv
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hTerm v)
    rw [Finset.sum_add_distrib,← Finset.sum_filter] at hh
    rw [show ((Finset.univ : Finset V).filter (fun v => v∈ed f))=ed f by ext v; simp,
      Finset.sum_const,nsmul_eq_mul,hK f hf] at hh
    simpa [div_eq_mul_inv] using hh.trans (add_le_add_left hBillSum ((d+1)*(1/d)))
  have hDiag : (∑ v : V,Q v)=(d+1)*(∑ a∈A,(x a)^2) := by
    unfold Q
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]
    simp [hK a ha]
  have hSlack := private_overlap_slack_identity A ed x (d+1) hK
  have hMoment :
      (∑ v : V,(p v)^2)=W^2+d*(∑ a∈A,(x a)^2)+M := by
    have hOpp := private_overlap_second_moment A ed x (d+1) hK
    have hW2 : (∑ a∈A,∑ b∈A.erase a,x a*x b)=W^2-(∑ a∈A,(x a)^2) := by
      unfold W rankLoad
      rw [pow_two,Finset.sum_mul,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum,← Finset.sum_erase_add _ _ ha,pow_two]
      ring
    have hM :
        (∑ a∈A,∑ b∈A.erase a,x a*x b*((ed a∩ed b).card:ℝ)) =
        M+(∑ a∈A,∑ b∈A.erase a,x a*x b) := by
      unfold M
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
      ring
    change (∑ v : V,(p v)^2)=_ at hOpp
    rw [hM,hW2] at hOpp
    linarith only [hOpp]
  have hCount : W^2/d-d*(∑ a∈A,(x a)^2)+M/d≤M+(d+1)/d := by
    rw [Finset.sum_sub_distrib,← Finset.sum_div,hDiag,hMoment] at hTot
    have hD (z : ℝ) : (d*z)/d=z := mul_div_cancel_left₀ z hd.ne'
    rw [add_div,add_div,hD] at hTot
    linarith only [hTot]
  have hM0 : 0≤M := by
    apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro b hb
    have hB := (Finset.mem_erase.mp hb).2
    have hOne : (1:ℝ)≤(ed a∩ed b).card := by
      exact_mod_cast Finset.card_pos.mpr (hMeet a ha b hB)
    exact mul_nonneg (mul_nonneg (hx a ha) (hx b hB)) (sub_nonneg.mpr hOne)
  change (∑ v : V,p v*(1-p v))=(d+1)*W-W^2-((d+1)-1)*(∑ a∈A,(x a)^2)-M at hSlack
  have hSlack' : (∑ v : V,p v*(1-p v))=(d+1)*W-W^2-d*(∑ a∈A,(x a)^2)-M := by
    simpa using hSlack
  have hEnd := private_near_clique_slack_from_pair_count d (d+1) W η _ M _ hd rfl hW hSlack' hCount
  rw [private_heavy_slack_double_count A ed x p (fun _ => rfl)]
  exact hEnd.trans (sub_le_self _ (div_nonneg hM0 hd.le))

#print axioms private_actual_clique_slack_bound
end
end MatroidBounds
