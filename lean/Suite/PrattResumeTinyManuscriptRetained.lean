import Suite.PrattResumeTinyJointMain
import Suite.PrattResumeTinyActualRetained

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
theorem pratt_manuscript_tiny_retained (b : ℝ) (hb : 1≤b) :
    ∃ η ξ δ L₀ U₀ : ℝ, 0<η ∧ η≤1/16 ∧ 0<ξ ∧ ξ≤1 ∧ 0<δ ∧
    ∀ d : ℕ→ℕ, let h (q : ℕ) := ⌊ξ*Real.log (Real.log (q:ℝ))⌋₊
      let S (Q q : ℕ) := prattAllStoppedWords Q q ⌊12*Real.log (Real.log (Q:ℝ))⌋₊ (h q) b
      let bad (Q : ℕ) := (Finset.range Q).filter (fun x=>(Q+1+x).Prime ∧
        1/Real.log ((Q+1+x:ℕ):ℝ) < ∑ w∈S Q (Q+1+x),prattTinyWeight ((2:ℝ)^η) (Q+1+x) w)
      let G (q : ℕ) := q.Prime ∧ 2<q ∧ U₀≤Real.log (q:ℝ) ∧
        L₀≤Real.log (d q:ℝ) ∧ d q<q ∧ q≤2*d q ∧ q-(d q+1) ∉ bad (d q)
      (∀ Q : ℕ, L₀≤Real.log (Q:ℝ) →
          ((bad Q).card:ℝ)≤4*(Q:ℝ)*Real.exp (-δ*Real.log (Q:ℝ)/(2*Real.log (Real.log (Q:ℝ))))) ∧
      ∀ q, G q → ∀ W : Finset (List ℕ),
        (∀ w∈W, prattTinyWord b q w ∧ ∀ i ≤ w.length,G (readPrimePath q (w.take i))) →
        ∑ w∈W,prattTinyWeight ((2:ℝ)^η) q w ≤ Real.sqrt (Real.log (q:ℝ)) := by
  classical
  obtain ⟨η,ξ,δ,hη,hη',hξ,hξ',hδ,U₁,HA,L₁,HJ⟩:=pratt_manuscript_tiny_frontiers b hb
  obtain ⟨L₂,HL⟩:=pratt_tiny_actual_windows_eventual b (zero_le_one.trans hb)
  let L₀ := max (max L₁ L₂) 2
  let U₀ := max 16 U₁
  refine ⟨η,ξ,δ,L₀,U₀,hη,hη',hξ,hξ',hδ,?_⟩
  intro d
  dsimp only
  let h (q : ℕ) := ⌊ξ*Real.log (Real.log (q:ℝ))⌋₊
  let S (Q q : ℕ) := prattAllStoppedWords Q q ⌊12*Real.log (Real.log (Q:ℝ))⌋₊ (h q) b
  let bad (Q : ℕ) := (Finset.range Q).filter (fun x=>(Q+1+x).Prime ∧
    1/Real.log ((Q+1+x:ℕ):ℝ) < ∑ w∈S Q (Q+1+x),prattTinyWeight ((2:ℝ)^η) (Q+1+x) w)
  let G (q : ℕ) := q.Prime ∧ 2<q ∧ U₀≤Real.log (q:ℝ) ∧
    L₀≤Real.log (d q:ℝ) ∧ d q<q ∧ q≤2*d q ∧ q-(d q+1) ∉ bad (d q)
  have hL₁ {Q : ℕ} (H : L₀≤Real.log (Q:ℝ)) : L₁≤Real.log (Q:ℝ) :=
    (le_max_left _ _).trans ((le_max_left _ _).trans H)
  have hL₂ {Q : ℕ} (H : L₀≤Real.log (Q:ℝ)) : L₂≤Real.log (Q:ℝ) :=
    (le_max_right _ _).trans ((le_max_left _ _).trans H)
  have hU (q : ℕ) (hg : G q) : 16≤Real.log (q:ℝ) := (le_max_left _ _).trans hg.2.2.1
  have hGoodF (q : ℕ) (hg : G q) : ∑ w∈S (d q) q,prattTinyWeight ((2:ℝ)^η) q w≤1/Real.log (q:ℝ) := by
    let Q := d q
    let x := q-(Q+1)
    have hx : x<Q := by have := hg.2.2.2.2.1; have := hg.2.2.2.2.2.1; dsimp [x,Q]; omega
    have E : Q+1+x=q := by have := hg.2.2.2.2.1; dsimp [x,Q]; omega
    have H : x∉bad Q := hg.2.2.2.2.2.2
    apply le_of_not_gt
    intro HH
    apply H
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, by rw [E]; exact ⟨hg.1,HH⟩⟩
  change (∀ Q : ℕ, L₀≤Real.log (Q:ℝ) → _) ∧ ∀ q,G q → _
  refine ⟨fun Q H=>(HJ Q (hL₁ H)).2,fun q hg W hW=>?_⟩
  apply pratt_tiny_actual_retained b ((2:ℝ)^η) (by positivity) G h hU ?_ ?_ ?_ 
    ((W.image List.length).sup id) q hg W (fun w hw=>⟨?_,hW w hw⟩)
  · intro q H B A hB hA
    have E := HA q H.1 H.2.1 ((le_max_right _ _).trans H.2.2.1) B A
      (fun w hw=>⟨(hB w hw).1,fun i hi=>((hB w hw).2 i hi).1⟩)
      (fun w hw=>⟨(hA w hw).1,fun i hi=>((hA w hw).2 i hi).1⟩)
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul (by linarith [hU q H])]
    convert E using 2 <;> norm_num
  · intro q H J hJ
    have hDX := H.2.2.2
    let Q := d q
    let x := q-(Q+1)
    have hx : x<Q := by have := hDX.2.1; have := hDX.2.2.1; dsimp [x,Q]; omega
    have E : Q+1+x=q := by have := hDX.2.1; dsimp [x,Q]; omega
    have HH := (HJ Q (hL₁ hDX.1)).1 x hx
    dsimp only at HH
    rw [E] at HH
    apply le_trans _ (hGoodF q H)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun w _ _=>by unfold prattTinyWeight; positivity)
    intro w hw
    exact (HH w).2 ⟨(hJ w hw).1,fun i hi=>((hJ w hw).2 i hi).1⟩
  · intro q H w hw
    let Q := d q
    have hDX := H.2.2.2
    have hQ : 0<(Q:ℝ) := by
      have H₂ : 2≤Real.log (Q:ℝ) := (le_max_right _ _).trans hDX.1
      exact_mod_cast (show 0<Q by by_contra! F; norm_num [Nat.eq_zero_of_le_zero F] at H₂)
    have hLogu : 0≤Real.log (Real.log (q:ℝ)) := Real.log_nonneg (by linarith [hU q H])
    have hh : (h q:ℝ)≤Real.log (Real.log (q:ℝ)) :=
      (Nat.floor_le (mul_nonneg hξ.le hLogu)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hξ' hLogu)
    have HF := (HL Q q (h q) w (hL₂ hDX.1) hDX.2.1 hDX.2.2.1 hh hw).2.1 w.length
    rw [List.take_length] at HF
    have HqQ : Q*Q ≤ q*q := Nat.mul_le_mul hDX.2.1.le hDX.2.1.le
    have hqpos : 0<q := H.1.pos
    have hqreal : 0<(q:ℝ) := by exact_mod_cast hqpos
    have Hpos : 0<(readPrimePath q w : ℝ) := by
      exact_mod_cast (show 0<readPrimePath q w from
        (show 0<2^w.length*q by positivity).trans_le
          (primePath_doubling w q (pratt_tiny_word_multipliers b q w hw.1)))
    have HE := Real.log_le_log Hpos (show (readPrimePath q w:ℝ)≤(q:ℝ)*(q:ℝ) by exact_mod_cast HF.trans HqQ)
    rw [Real.log_mul hqreal.ne' hqreal.ne'] at HE
    linarith only [HE]
  · exact Finset.le_sup (f:=id) (Finset.mem_image_of_mem _ hw)

#print axioms pratt_manuscript_tiny_retained
end
end Pratt
