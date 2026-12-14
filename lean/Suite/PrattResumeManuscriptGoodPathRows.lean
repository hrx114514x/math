import Suite.PrattResumeGoodPathContraction
import Suite.PrattResumeFinitePrimeWords
import Suite.PrattResumeManuscriptLong
import Suite.PrattResumeTinyJointMain

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 5800000

/-- Actual manuscript continuation estimate for all words below a fixed
    bound. The only omitted vertices are the explicit small cutoff and
    three finite exceptional sets per chosen starting dyad. -/
theorem pratt_manuscript_good_path_rows :
    ∃ σ : ℕ, ∃ τ δ : ℝ, ∃ Q₀ : ℕ, 0<σ ∧ 1<τ ∧ 0<δ ∧ 2≤Q₀ ∧
      ∀ M : ℕ, ∃ E : ℕ→Finset ℕ,
      (∀ Q≥Q₀, ((E Q).card:ℝ)≤6*(Q:ℝ)*Real.exp
        (-δ*Real.log (Q:ℝ)/(2*Real.log (Real.log (Q:ℝ))))) ∧
      ∀ d : ℕ→ℕ,
      let G (q : ℕ) := q.Prime ∧ q≤M ∧ Q₀≤d q ∧
        d q<q ∧ q≤2*d q ∧ q-(d q+1)∉E (d q)
      ∀ q,G q→∀ W : Finset (List ℕ),(∀ w∈W,prattGoodPath G q w) →
        ∑ w∈W,prattTiltedWord σ τ q w≤2*Real.sqrt (Real.log (q:ℝ)) := by
  classical
  obtain ⟨b,σ,e,hb,hσ,he,Q₁,HL⟩:=pratt_manuscript_large_links
  have hb₁ : 1≤b := by linarith
  have hb₂ : 2≤b := by linarith
  obtain ⟨η,ξ,δ,hη,hη',hξ,hξ',hδ,U₁,HA,L₁,HF⟩:=pratt_manuscript_tiny_frontiers b hb₁
  let τ := (2:ℝ)^η
  have hτ : 1<τ := Real.one_lt_rpow (by norm_num) hη
  have hτ₂ : τ≤2 := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ)≤2) (hη'.trans (by norm_num : (1:ℝ)/16≤1)))
  let h (q : ℕ) := ⌊ξ*Real.log (Real.log (q:ℝ))⌋₊
  have hh (q : ℕ) (hq : 1≤Real.log (q:ℝ)) : (h q:ℝ)≤Real.log (Real.log (q:ℝ)) := by
    have H := Real.log_nonneg hq
    exact (Nat.floor_le (mul_nonneg hξ.le H)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hξ' H)
  obtain ⟨δ₂,L₂,hδ₂,HT⟩:=pratt_attach_actual b τ hb₂ hτ.le hτ₂ h hh U₁ HA
  obtain ⟨L₃,HW⟩:=pratt_tiny_actual_windows_eventual b (zero_le_one.trans hb₁)
  let U₀ := max (max (max L₁ L₂) L₃) (max U₁ 16)
  let Q₀ := max (max Q₁ 2) ⌈Real.exp U₀⌉₊
  let c := min (min e δ) δ₂
  have hc : 0<c := lt_min (lt_min he hδ) hδ₂
  have hcL : c≤e := (min_le_left _ _).trans (min_le_left _ _)
  have hcF : c≤δ := (min_le_left _ _).trans (min_le_right _ _)
  have hcT : c≤δ₂ := min_le_right _ _
  have hQ₂ : 2≤Q₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hBase (Q : ℕ) (hQ : Q₀≤Q) : U₀≤Real.log (Q:ℝ) := by
    have H : Real.exp U₀≤(Q:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hQ))
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) H
  have hU (Q : ℕ) (hQ : Q₀≤Q) : 16≤Real.log (Q:ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hBase Q hQ))
  refine ⟨σ,τ,c,Q₀,hσ,hτ,hc,hQ₂,fun M=>?_⟩
  let T (Q x : ℕ) := prattFiniteAttachments b h M (Q+1+x)
  let S (Q x : ℕ) := prattAllStoppedWords Q (Q+1+x)
    ⌊12*Real.log (Real.log (Q:ℝ))⌋₊ (h (Q+1+x)) b
  let EF (Q : ℕ) := (Finset.range Q).filter fun x=>
    (Q+1+x).Prime ∧ 1/Real.log ((Q+1+x:ℕ):ℝ)<∑ w∈S Q x,prattTinyWeight τ (Q+1+x) w
  have hLong (Q : ℕ) (hQ : Q₀≤Q) := HL Q ((le_max_left _ _).trans ((le_max_left _ _).trans hQ))
  have hFront (Q : ℕ) (hQ : Q₀≤Q) := HF Q
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hBase Q hQ))))
  have hAttach (Q : ℕ) (hQ : Q₀≤Q) := HT Q
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hBase Q hQ))))
    (T Q) (fun _ _ _ hw=>(Finset.mem_filter.mp hw).2)
  choose EL hEL_card hEL_row using hLong
  choose ET hET_card hET_row using hAttach
  let E (Q : ℕ) := if H:Q₀≤Q then EL Q H ∪ EF Q ∪ ET Q H else ∅
  refine ⟨E,?_,?_⟩
  · intro Q hQ
    let L := Real.log (Q:ℝ)
    let U := Real.log L
    have hL : 0<L := by linarith only [hU Q hQ]
    have hU' : 0<U := Real.log_pos (by linarith only [hU Q hQ])
    have hComp (a : ℝ) (ha : c≤a) : Real.exp (-a*L/(2*U))≤Real.exp (-c*L/(2*U)) := by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg ha) hL.le) (by positivity)
    have hQ' : 0≤(Q:ℝ) := by positivity
    have H₁ := hEL_card Q hQ
    change ((EL Q hQ).card:ℝ) ≤ (Q:ℝ)*Real.exp (-(e*L/U)/2) at H₁
    rw [show -(e*L/U)/2=(-e*L)/(2*U) by ring] at H₁
    have H₂ : ((EF Q).card:ℝ)≤4*(Q:ℝ)*Real.exp (-δ*L/(2*U)) := (hFront Q hQ).2
    have H₃ : ((ET Q hQ).card:ℝ)≤(Q:ℝ)*Real.exp (-δ₂*L/(2*U)) := hET_card Q hQ
    have Hcard := (Finset.card_union_le (EL Q hQ ∪ EF Q) (ET Q hQ)).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have HH : (((EL Q hQ ∪ EF Q ∪ ET Q hQ).card):ℝ)≤
        ((EL Q hQ).card:ℝ)+((EF Q).card:ℝ)+((ET Q hQ).card:ℝ) := by exact_mod_cast Hcard
    have HTot := add_le_add
      (add_le_add (H₁.trans (mul_le_mul_of_nonneg_left (hComp _ hcL) hQ'))
        (H₂.trans (mul_le_mul_of_nonneg_left (hComp _ hcF) (by positivity))))
      (H₃.trans (mul_le_mul_of_nonneg_left (hComp _ hcT) hQ'))
    change ((E Q).card:ℝ)≤6*(Q:ℝ)*Real.exp (-c*L/(2*U))
    rw [show E Q=EL Q hQ ∪ EF Q ∪ ET Q hQ by simp [E,hQ]]
    linarith only [HH,HTot]
  · intro d
    dsimp only
    let G (q : ℕ) := q.Prime ∧ q≤M ∧ Q₀≤d q ∧
      d q<q ∧ q≤2*d q ∧ q-(d q+1)∉E (d q)
    have hG (q : ℕ) (hg : G q) : q.Prime ∧ 16≤Real.log (q:ℝ) := by
      have hdp : 0<d q := by have HH:=hg.2.2.1; omega
      exact ⟨hg.1,(hU _ hg.2.2.1).trans (Real.log_le_log (by exact_mod_cast hdp)
        (by exact_mod_cast hg.2.2.2.1.le))⟩
    apply pratt_actual_good_path_contraction σ b τ (zero_le_one.trans hτ.le) hτ₂ h G hG ?_ ?_ ?_
    · intro q hg W hW
      have hEnd (p : ℕ) (hp : G p) (w : List ℕ) (hw : prattTinyStopped b p (h p) w) :
          Real.log (readPrimePath p w:ℝ)≤2*Real.log (p:ℝ) := by
        have hDp : 0<(d p:ℝ) := by have HH := hp.2.2.1; exact_mod_cast (show 0<d p by omega)
        have hQ := hBase _ hp.2.2.1
        have HL₃ : L₃≤Real.log (d p:ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hQ)
        have H := (HW (d p) p (h p) w HL₃ hp.2.2.2.1 hp.2.2.2.2.1
          (hh _ (by linarith only [(hG p hp).2])) hw).2.1 w.length
        rw [List.take_length] at H
        have Hpos : 0<(readPrimePath p w:ℝ) := by
          exact_mod_cast ((Nat.mul_pos (by positivity) hp.1.pos).trans_le
            (primePath_doubling w p (pratt_tiny_word_multipliers b p w hw.1)))
        have H' := Real.log_le_log Hpos (show (readPrimePath p w:ℝ)≤(d p:ℝ)*(d p:ℝ) by exact_mod_cast H)
        rw [Real.log_mul hDp.ne' hDp.ne'] at H'
        have H'' := Real.log_le_log hDp (show (d p:ℝ)≤p by exact_mod_cast hp.2.2.2.1.le)
        linarith only [H',H'']
      have hAp (p : ℕ) (hp : G p) (B A : Finset (List ℕ))
          (hB : ∀ w∈B,prattTinyBefore b p w ∧ ∀ i ≤ w.length,G (readPrimePath p (w.take i)))
          (hA : ∀ w∈A,prattTinyAfterEarly b p (h p) w ∧ ∀ i ≤ w.length,G (readPrimePath p (w.take i))) :
          (∑ w∈B,prattTinyWeight τ p w)+(∑ w∈A,prattTinyWeight τ p w)≤Real.sqrt (Real.sqrt (Real.log (p:ℝ))) := by
        have hDp : 0<(d p:ℝ) := by have HH:=hp.2.2.1; exact_mod_cast (show 0<d p by omega)
        have HP := Real.log_le_log hDp (show (d p:ℝ)≤p by exact_mod_cast hp.2.2.2.1.le)
        have HU : U₁≤Real.log (p:ℝ) :=
          (le_max_left _ _).trans ((le_max_right _ _).trans ((hBase _ hp.2.2.1).trans HP))
        have hp₂ : 2<p := by have HH := hp.2.2.1; have HH' := hp.2.2.2.1; omega
        have HH := HA p hp.1 hp₂ HU B A
          (fun w hw=>⟨(hB w hw).1,fun i hi=>((hB w hw).2 i hi).1⟩)
          (fun w hw=>⟨(hA w hw).1,fun i hi=>((hA w hw).2 i hi).1⟩)
        rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul (by linarith only [(hG p hp).2])]
        convert HH using 2 <;> norm_num
      have hFp (p : ℕ) (hp : G p) (A : Finset (List ℕ))
          (hA : ∀ w∈A,prattTinyStopped b p (h p) w ∧ ∀ i ≤ w.length,G (readPrimePath p (w.take i))) :
          ∑ w∈A,prattTinyWeight τ p w≤1/Real.log (p:ℝ) := by
        let Q := d p
        let x := p-(Q+1)
        have hx : x<Q := by have H:=hp.2.2.2; dsimp [x,Q]; omega
        have EQ : Q+1+x=p := by have H:=hp.2.2.2.1; dsimp [x,Q]; omega
        have Hbad : x∉E Q := hp.2.2.2.2.2
        have hE : E Q=EL Q hp.2.2.1 ∪ EF Q ∪ ET Q hp.2.2.1 := by simp [E,Q,hp.2.2.1]
        have hNE : x∉EF Q := by
          intro hE'
          exact Hbad (by rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hE'))
        have Hmem := (hFront Q hp.2.2.1).1 x hx
        have Hsub : A⊆S Q x := by
          intro w hw
          have HH := Hmem w
          change w∈S Q x ↔ prattTinyStopped b (Q+1+x) (h (Q+1+x)) w ∧
            ∀ i ≤ w.length,(readPrimePath (Q+1+x) (w.take i)).Prime at HH
          rw [EQ] at HH
          exact HH.mpr ⟨(hA w hw).1,fun i hi=>((hA w hw).2 i hi).1⟩
        have HFrow : (∑ w∈S Q x,prattTinyWeight τ p w)≤1/Real.log (p:ℝ) := by
          apply le_of_not_gt
          intro HH
          apply hNE
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx,by rw [EQ]; exact ⟨hp.1,HH⟩⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg Hsub
          (fun w _ _=>by unfold prattTinyWeight; positivity)).trans HFrow
      have B := pratt_tiny_actual_retained_strong b τ (zero_le_one.trans hτ.le) G h
        (fun q hq=>(hG q hq).2) hAp hFp hEnd ((W.image List.length).sup id) q hg W
        (fun w hw=>⟨Finset.le_sup (f:=id) (Finset.mem_image_of_mem _ hw),(hW w hw).2,(hW w hw).1.2⟩)
      rw [pratt_early_part_sum_eq]
      exact B
    · intro q hg T' hT
      let Q := d q
      let x := q-(Q+1)
      have hx : x<Q := by have H:=hg.2.2.2; dsimp [x,Q]; omega
      have EQ : Q+1+x=q := by have H:=hg.2.2.2.1; dsimp [x,Q]; omega
      have hN : x∉EL Q hg.2.2.1 := by
        intro hE'
        apply hg.2.2.2.2.2
        change x∈E Q
        rw [show E Q=EL Q hg.2.2.1 ∪ EF Q ∪ ET Q hg.2.2.1 by simp [E,Q,hg.2.2.1]]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hE')
      have H := hEL_row Q hg.2.2.1 x hx (by rw [EQ]; exact hg.1) hN
      rw [EQ] at H
      exact H T' hT
    · intro q hg W hW
      let Q := d q
      let x := q-(Q+1)
      have hx : x<Q := by have H:=hg.2.2.2; dsimp [x,Q]; omega
      have EQ : Q+1+x=q := by have H:=hg.2.2.2.1; dsimp [x,Q]; omega
      have hN : x∉ET Q hg.2.2.1 := by
        intro hE'
        apply hg.2.2.2.2.2
        change x∈E Q
        rw [show E Q=EL Q hg.2.2.1 ∪ EF Q ∪ ET Q hg.2.2.1 by simp [E,Q,hg.2.2.1]]
        exact Finset.mem_union_right _ hE'
      have H := hET_row Q hg.2.2.1 x hx (by rw [EQ]; exact hg.1) hN
      change (∑ w∈prattFiniteAttachments b h M (Q+1+x),prattAttachTrueWeight (Q+1+x) τ w)≤_ at H
      rw [EQ] at H
      apply le_trans _ H
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (fun w hw=>pratt_finite_attachment_mem b h M q G (fun a ha=>⟨ha.1,ha.2.1⟩) w (hW w hw))
      intro w _ _
      cases w <;> unfold prattAttachTrueWeight prattAttachSuffixWeight
      · norm_num
      · positivity

#print axioms pratt_manuscript_good_path_rows
end
end Pratt
