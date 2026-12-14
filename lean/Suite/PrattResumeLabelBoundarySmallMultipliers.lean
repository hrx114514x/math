import Suite.PrattResumeLabelFirstLargeChild

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1900000

theorem pratt_label_affine_pair_rows :
    ∃ K : ℝ,0<K ∧ ∀ (X m : ℕ),256≤Real.log (X:ℝ) →
      0<m → m≤prattLabelLargeMultiplierCut X →
      ((prattLabelAffinePairWindow X m).card:ℝ)≤
        K*(X:ℝ)/(Real.log (X:ℝ))^2*(1/(m.totient:ℝ))+2 := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_prime_pairs_source
  refine ⟨4*K,by positivity,?_⟩
  intro X m hU hm hmL
  let U := Real.log (X:ℝ)
  let R := X/m
  let l := Real.log (R:ℝ)
  have hUp : 0<U := by unfold U; linarith
  obtain ⟨hX,_,_,_,_,hScale⟩:=pratt_label_large_multiplier_scale X hU
  obtain ⟨hR₃,hRLog⟩:=hScale m hm hmL
  change U/2≤l at hRLog
  have hl : 0<l := by linarith
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hmT : (0:ℝ)<m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have H : ((prattLabelAffinePairWindow X m).card:ℝ)≤
        ((prattLabelPrimePairDyad m R).card:ℝ)+2 := by
    exact_mod_cast pratt_label_pair_window_count X m hm
  have hR : (R:ℝ)≤(X:ℝ)/(m:ℝ) := (le_div_iff₀ hm').mpr (by
      change ((X/m:ℕ):ℝ)*m≤X
      exact_mod_cast Nat.div_mul_le_self X m)
  have hL : (U/2)^2≤l^2 := pow_le_pow_left₀ (by positivity) hRLog 2
  have hBound : (R:ℝ)/l^2≤((X:ℝ)/(m:ℝ))/(U/2)^2 :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hL).trans
        (div_le_div_of_nonneg_right hR (sq_nonneg _))
  refine H.trans (add_le_add_right ((HK R m hR₃ hm).trans ?_) _)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBound hK.le)
    (div_nonneg hm'.le hmT.le)).trans_eq (by field_simp [hm'.ne',hmT.ne',hUp.ne']; ring)

theorem pratt_label_affine_pair_prefix :
    ∃ K : ℝ,0<K ∧ ∀ (X L : ℕ),256≤Real.log (X:ℝ) →
      0<L → L≤prattLabelLargeMultiplierCut X →
      (∑ m∈Finset.Icc 1 L,((prattLabelAffinePairWindow X m).card:ℝ))≤
        K*(X:ℝ)/(Real.log (X:ℝ))^2*(1+Real.log (L:ℝ))+2*L := by
  obtain ⟨K,hK,HK⟩:=pratt_label_affine_pair_rows
  refine ⟨K*Real.exp 1,by positivity,?_⟩
  intro X L hU hL hCut
  refine (Finset.sum_le_sum (fun m hm=>HK X m hU (Finset.mem_Icc.mp hm).1
    ((Finset.mem_Icc.mp hm).2.trans hCut))).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    Nat.card_Icc,show L+1-1=L by omega]
  have HT := pratt_totient_harmonic_upper L hL
  calc
    _ ≤ (K*(X:ℝ)/(Real.log (X:ℝ))^2)*((Real.exp 1)*(1+Real.log (L:ℝ)))+(L:ℝ)*2 :=
      add_le_add_right (mul_le_mul_of_nonneg_left HT (by positivity)) _
    _ = _ := by ring

/-- Actual small-multiplier part of any nonnegative weighted boundary
set, before the final polylogarithmic-to-exponential comparison. -/
theorem pratt_label_boundary_small_multiplier_budget :
    ∃ K : ℝ,0<K ∧ ∀ (X L : ℕ),256≤Real.log (X:ℝ) →
      0<L → L≤prattLabelLargeMultiplierCut X →
      ∀ (V : Finset (ℕ×ℕ)) (w : ℕ→ℝ) (C : ℝ),0≤C →
        (∀ q,0≤w q) →
        (∀ z∈V,z.1.Prime ∧ X<z.1 ∧ z.1≤2*X ∧ z.2.Prime ∧
          z.2≤2*X ∧ z.2∣z.1-1 ∧ (z.1-1)/z.2≤L ∧ w z.2≤C) →
        (∑ z∈V,w z.2)≤C*(K*(X:ℝ)/(Real.log (X:ℝ))^2*(1+Real.log (L:ℝ))+2*L) := by
  obtain ⟨K,hK,HK⟩:=pratt_label_affine_pair_prefix
  refine ⟨K,hK,?_⟩
  intro X L hU hL hCut V w C hC hw hV
  let F (z : ℕ×ℕ) : ℕ×ℕ := ((z.1-1)/z.2,z.2)
  let S := (Finset.Icc 1 L).sigma (prattLabelAffinePairWindow X)
  let S' := S.image (fun a=>(a.1,a.2))
  have hRec (z : ℕ×ℕ) (hz : z∈V) : (F z).1*z.2+1=z.1 := by
    have H := hV z hz
    unfold F
    rw [Nat.div_mul_cancel H.2.2.2.2.2.1,Nat.sub_add_cancel H.1.one_lt.le]
  have hSub : V.image F⊆S' := by
    intro y hy
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨hp,hp₁,hp₂,hq,hq₂,hD,hm,hW⟩:=hV z hz
    have hM₁ : 1≤(F z).1 := by
      by_contra! h
      have H : (F z).1=0 := by omega
      have HH := hRec z hz
      rw [H,zero_mul,zero_add] at HH
      exact hp.ne_one HH.symm
    have H := hRec z hz
    refine Finset.mem_image.mpr ⟨⟨(F z).1,z.2⟩,Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨hM₁,hm⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hq.pos,hq₂⟩,hq,?_ ,?_ ,?_⟩⟩,rfl⟩
    · simpa only [H] using hp
    · simpa only [H] using hp₁
    · simpa only [H] using hp₂
  have hInj : Set.InjOn F (↑V : Set (ℕ×ℕ)) := by
    intro z hz z' hz' HE
    have H₂' : (F z).2=(F z').2 := congrArg (fun x : ℕ×ℕ=>x.2) HE
    have H₂ : z.2=z'.2 := H₂'
    refine Prod.ext ?_ H₂
    rw [←hRec z hz,←hRec z' hz',HE,H₂]
  have hCard : (V.card:ℝ)≤∑ m∈Finset.Icc 1 L,((prattLabelAffinePairWindow X m).card:ℝ) := by
    have H : V.card≤S.card :=
      ((Finset.card_image_of_injOn hInj).symm.le.trans (Finset.card_le_card hSub)).trans Finset.card_image_le
    rw [show S.card=∑ m∈Finset.Icc 1 L,(prattLabelAffinePairWindow X m).card from Finset.card_sigma _ _] at H
    exact_mod_cast H
  calc
    _ ≤ ∑ _z∈V,C := Finset.sum_le_sum (fun z hz=>(hV z hz).2.2.2.2.2.2.2)
    _ = C*(V.card:ℝ) := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hCard.trans (HK X L hU hL hCut)) hC

#print axioms pratt_label_boundary_small_multiplier_budget
end
end Pratt
