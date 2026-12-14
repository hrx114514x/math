import Suite.PrattResumeLabelGenericBilinearDyad
import Suite.PrattResumeLabelDepthFourier
import Suite.PrattResumeLabelCenteredAbsorb
import Suite.PrattResumeLabelRenewalBounds
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2600000

theorem pratt_labels_depth_mixed_prime_dyad (H : PrattLabelsExternalH)
    (a d : ℝ) (ha : 0<a) (ha' : a<1/2) (hd : 1-a<d) :
    ∀ᶠ X : ℕ in atTop,let U := Real.log (X:ℝ)
      ∀ (z w : ℂ),‖z‖≤1→‖w‖≤1→
      ∀ g h : ℕ→ℝ, (∀ q,q.Prime→|g q|≤1) → (∀ q,q.Prime→|h q|≤1) →
      let G := prattLabelDepthGenerating z g
      let F := prattLabelDepthGenerating w h
      ‖(∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,G p*star (F p))-
        (z*star w)*(Complex.ofReal ((X:ℝ)/U)*prattLabelMixedDyadModel X G F)‖≤3*(X:ℝ)*U^d := by
  let B := 2/Real.log 2
  let C := 8*(1+2*B)*Real.log 2
  have hB : 0<B := by unfold B; positivity
  have hC : 0<C := by unfold C; positivity
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [pratt_labels_generic_mixed_child_dyad H a B d ha ha' hB hd,
    hLog.eventually (pratt_label_absorb_real_power 0 d C 1 (by linarith) hC.le (by norm_num)),
    eventually_ge_atTop (2:ℕ)] with X HX hU hX
  dsimp only
  intro z w hz hw g h hg hh
  let G := prattLabelDepthGenerating z g
  let F := prattLabelDepthGenerating w h
  let U := Real.log (X:ℝ)
  let P := (Finset.Icc (X+1) (2*X)).filter Nat.Prime
  let Q (p : ℕ) := ∑ q∈children p,G q
  let R (p : ℕ) := ∑ q∈children p,F q
  have hG (q : ℕ) (hq : q.Prime) : ‖G q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound z hz g hg q hq).trans (pratt_label_vertices_log_upper q hq)
  have hF (q : ℕ) (hq : q.Prime) : ‖F q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound w hw h hh q hq).trans (pratt_label_vertices_log_upper q hq)
  have hChild (p : ℕ) (hp : p.Prime) : ‖Q p‖≤B*Real.log (p:ℝ) ∧ ‖R p‖≤B*Real.log (p:ℝ) := by
    have hS := mul_le_mul_of_nonneg_left (children_log_sum_le hp) hB.le
    rw [Finset.mul_sum] at hS
    exact ⟨(norm_sum_le _ _).trans ((Finset.sum_le_sum (fun q hq=>hG q (child_prime hq))).trans hS),
      (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun q hq=>hF q (child_prime hq))).trans hS)⟩
  have hPt (p : ℕ) (hp : p∈P) : ‖G p*star (F p)-(z*star w)*(Q p*star (R p))‖≤
      1+2*B*Real.log (p:ℝ) := by
    obtain ⟨hI,hpP⟩ := Finset.mem_filter.mp hp
    have hp₀ : 2<p := by have H:=(Finset.mem_Icc.mp hI).1; omega
    have h₁ : G p=(g p:ℂ)+z*Q p := pratt_label_depth_generating_recursion z g hp₀
    have h₂ : F p=(h p:ℂ)+w*R p := pratt_label_depth_generating_recursion w h hp₀
    have hQ := (hChild p hpP).1
    have hR := (hChild p hpP).2
    have hgp : ‖(g p:ℂ)‖≤1 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hg p hpP
    have hhp : ‖(h p:ℂ)‖≤1 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hh p hpP
    have he : G p*star (F p)-(z*star w)*(Q p*star (R p))=
      (g p:ℂ)*star (h p:ℂ)+
      ((g p:ℂ)*(star w*star (R p))+z*Q p*star (h p:ℂ)) := by
      rw [h₁,h₂,star_add,star_mul]
      ring
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans ?_))
    · rw [norm_mul,norm_star]
      exact (mul_le_mul hgp hhp (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    · simp only [norm_mul,norm_star]
      have e₁ := mul_le_mul hgp (mul_le_mul hw hR (norm_nonneg _) (by norm_num)) (by positivity) (by norm_num)
      have e₂ := mul_le_mul (mul_le_mul hz hQ (norm_nonneg _) (by norm_num)) hhp (norm_nonneg _) (by positivity)
      linarith only [e₁,e₂]
  have hTheta := pratt_label_theta_linear_bound P (2*X) (by omega)
    (fun p hp=>⟨(Finset.mem_filter.mp hp).2,(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩)
  have hTot : (∑ p∈P,(1+2*B*Real.log (p:ℝ)))≤C*(X:ℝ) := by
    have hL (p : ℕ) (hp : p∈P) : 1≤Real.log (p:ℝ) := by
      have hP₃ : (3:ℝ)≤p := by exact_mod_cast (show 3≤p by have h:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega)
      exact (Real.le_log_iff_exp_le (by linarith)).mpr ((Real.exp_one_lt_d9.trans_le (by norm_num)).le.trans hP₃)
    calc
      _ ≤ ∑ p∈P,(1+2*B)*Real.log (p:ℝ) := Finset.sum_le_sum (fun p hp=>by linarith only [hL p hp])
      _ = (1+2*B)*(∑ p∈P,Real.log (p:ℝ)) := by rw [Finset.mul_sum]
      _ ≤ (1+2*B)*(4*((2*X:ℕ):ℝ)*Real.log 2) := mul_le_mul_of_nonneg_left hTheta (by positivity)
      _ = _ := by unfold C; push_cast; ring
  have hTip : ‖(∑ p∈P,G p*star (F p))-(z*star w)*(∑ p∈P,Q p*star (R p))‖≤(X:ℝ)*U^d := by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    refine ((norm_sum_le _ _).trans ((Finset.sum_le_sum hPt).trans hTot)).trans ?_
    change C*U^(0:ℝ)≤1*U^d at hU
    rw [Real.rpow_zero,mul_one,one_mul] at hU
    exact (mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
  have hMain := HX G F hG hF
  let M := Complex.ofReal ((X:ℝ)/U)*prattLabelMixedDyadModel X G F
  have hMain' : ‖(z*star w)*((∑ p∈P,Q p*star (R p))-M)‖≤2*(X:ℝ)*U^d := by
    rw [norm_mul,norm_mul,norm_star]
    have hC₀ : ‖z‖*‖w‖≤1 := (mul_le_mul hz hw (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    exact ((mul_le_mul_of_nonneg_right hC₀ (norm_nonneg _)).trans_eq (one_mul _)).trans hMain
  have HE : (∑ p∈P,G p*star (F p))-(z*star w)*M=
      ((∑ p∈P,G p*star (F p))-(z*star w)*(∑ p∈P,Q p*star (R p)))+
      (z*star w)*((∑ p∈P,Q p*star (R p))-M) := by ring
  change ‖(∑ p∈P,G p*star (F p))-(z*star w)*M‖≤_
  rw [HE]
  exact (norm_add_le _ _).trans ((add_le_add hTip hMain').trans_eq (by ring))

#print axioms pratt_labels_depth_mixed_prime_dyad
end
end Pratt
