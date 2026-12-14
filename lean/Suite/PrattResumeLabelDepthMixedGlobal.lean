import Suite.PrattResumeLabelComplexSignedCumulativeScaled
import Suite.PrattResumeLabelDepthMixedDyad
import Suite.PrattResumeLabelDepthLogGeometry
import Suite.PrattResumeLabelMixedModelCompare
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2700000

/-- True all-real mixed prime-prefix arithmetic for the original complex
generating functions. The model still keeps its actual diagonal explicitly. -/
theorem pratt_labels_depth_mixed_global_model (H : PrattLabelsExternalH)
    (a d : ℝ) (ha : 0<a) (ha' : a<1/2) (hd : 1-a<d) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,
      ∀ (z w : ℂ),‖z‖≤1→‖w‖≤1→
      ∀ g h : ℕ→ℝ, (∀ q,q.Prime→|g q|≤1) → (∀ q,q.Prime→|h q|≤1) →
      let G := prattLabelDepthGenerating z g
      let F := prattLabelDepthGenerating w h
      ‖prattLabelDepthMean (fun p=>G p*star (F p)) u-
        (z*star w)*(prattLabelComplexFullModel u G F/(u:ℂ))‖≤K*u^d := by
  let B := 2/Real.log 2
  have hB : 0<B := by unfold B; positivity
  obtain ⟨K,hK,HK⟩:=pratt_label_complex_full_model_compare B hB
  let C := K+B^2
  have hC : 0≤C := by unfold C; positivity
  have hd₀ : 0<d := by linarith
  obtain ⟨N₀,HN₀⟩:=eventually_atTop.mp (pratt_labels_depth_mixed_prime_dyad H a d ha ha' hd)
  refine ⟨4+K+9*C,by positivity,?_⟩
  filter_upwards [pratt_label_complex_dyadic_log_scaled C hC d hd₀.le,pratt_label_depth_log_geometry N₀]
    with u hCumul hGeom
  intro z w hz hw g h hg hh
  let G := prattLabelDepthGenerating z g
  let F := prattLabelDepthGenerating w h
  let N := ⌊Real.exp u⌋₊
  let P := (Finset.Icc 1 N).filter Nat.Prime
  let f (p : ℕ) := if p.Prime then G p*star (F p) else 0
  let W := (z*star w)*(prattLabelComplexFullModel u G F/(u:ℂ))
  have hu : 16≤u := hGeom.1
  have hu₀ : 0<u := by linarith
  have hF₁ (p : ℕ) (hp : p.Prime) : ‖G p‖≤B*Real.log (p:ℝ) :=
    (pratt_label_depth_generating_bound z hz g hg p hp).trans (pratt_label_vertices_log_upper p hp)
  have hF₂ (p : ℕ) (hp : p.Prime) : ‖F p‖≤B*Real.log (p:ℝ) :=
    (pratt_label_depth_generating_bound w hw h hh p hp).trans (pratt_label_vertices_log_upper p hp)
  have hPhi : ‖z*star w‖≤1 := by
    rw [norm_mul,norm_star]
    exact (mul_le_mul hz hw (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hPt (p : ℕ) (hp : p≤N) : ‖f p‖≤C*u^2 := by
    unfold f
    split_ifs with hpp
    · have hP₀ : 0<(p:ℝ) := by exact_mod_cast hpp.pos
      have hpU : Real.log (p:ℝ)≤u :=
        (Real.log_le_log hP₀ ((Nat.le_floor_iff (Real.exp_pos _).le).mp hp)).trans_eq (Real.log_exp _)
      have hF₁' := (hF₁ p hpp).trans (mul_le_mul_of_nonneg_left hpU hB.le)
      have hF₂' := (hF₂ p hpp).trans (mul_le_mul_of_nonneg_left hpU hB.le)
      rw [norm_mul,norm_star]
      refine (mul_le_mul hF₁' hF₂' (norm_nonneg _) (by positivity)).trans ?_
      unfold C
      nlinarith only [mul_nonneg hK.le (sq_nonneg u)]
    · simpa using (mul_nonneg hC (sq_nonneg u))
  have hW : ‖W‖≤C*u^2 := by
    have H := (HK u u u (by linarith) hu₀.le le_rfl (by linarith) le_rfl
      (by linarith [Real.sqrt_nonneg u]) G F hF₁ hF₂).1
    unfold W
    rw [norm_mul]
    refine (mul_le_mul hPhi H (norm_nonneg _) (by norm_num)).trans ?_
    unfold C
    nlinarith only [mul_nonneg hK.le (show 0≤u*(u-1) by exact mul_nonneg hu₀.le (by linarith)),
      mul_nonneg (sq_nonneg B) (sq_nonneg u)]
  have hDy (X : ℕ) (hX : ⌈Real.exp u/u^4⌉₊≤X) (hNU : 2*X≤N) :
      ‖(∑ p∈Finset.Icc (X+1) (2*X),f p)-(X:ℂ)*W‖≤(X:ℝ)*((3+K)*u^d) := by
    let U := Real.log (X:ℝ)
    let α := U-Real.sqrt U
    obtain ⟨hXX,hX₀,hU₁,hU₂,hα,hαU,hGap,hN⟩:=hGeom.2 X hX hNU
    change u/2≤U at hU₁
    change U≤u at hU₂
    change 0≤α at hα
    change α≤u at hαU
    change u-α≤2*Real.sqrt u at hGap
    change prattLabelInteriorNatCut X=⌊Real.exp α⌋₊ at hN
    let M₁ := prattLabelComplexFullModel α G F/(U:ℂ)
    let M₂ := prattLabelComplexFullModel u G F/(u:ℂ)
    have H := HN₀ X hXX z w hz hw g h hg hh
    have hId := pratt_label_mixed_model_full_at_cut X α G F hN
    change ‖(∑ p∈((Finset.Icc (X+1) (2*X)).filter Nat.Prime),G p*star (F p))-
      (z*star w)*(Complex.ofReal ((X:ℝ)/U)*prattLabelMixedDyadModel X G F)‖≤3*(X:ℝ)*U^d at H
    rw [hId] at H
    have H' : ‖(∑ p∈Finset.Icc (X+1) (2*X),f p)-(X:ℂ)*((z*star w)*M₁)‖≤3*(X:ℝ)*U^d := by
      rw [←Finset.sum_filter (p:=Nat.Prime)]
      rw [show (X:ℂ)*((z*star w)*M₁)=(z*star w)*(Complex.ofReal ((X:ℝ)/U)*prattLabelComplexFullModel α G F) by
        unfold M₁
        push_cast
        ring]
      exact H
    have hMod := (HK α U u (by linarith) hα (by unfold α; linarith [Real.sqrt_nonneg U]) hU₁ hU₂ hGap G F hF₁ hF₂).2
    change ‖M₁-M₂‖≤K*Real.sqrt u at hMod
    have hMd : ‖(X:ℂ)*(z*star w)*(M₁-M₂)‖≤(X:ℝ)*(K*Real.sqrt u) := by
      rw [norm_mul,norm_mul,Complex.norm_natCast]
      exact mul_le_mul ((mul_le_mul_of_nonneg_left hPhi (Nat.cast_nonneg _)).trans_eq (mul_one _))
        hMod (norm_nonneg _) (Nat.cast_nonneg _)
    have hE : Real.sqrt u≤u^d := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hP : U^d≤u^d := Real.rpow_le_rpow (by linarith) hU₂ hd₀.le
    have he : (∑ p∈Finset.Icc (X+1) (2*X),f p)-(X:ℂ)*W=
        ((∑ p∈Finset.Icc (X+1) (2*X),f p)-(X:ℂ)*((z*star w)*M₁))+
        (X:ℂ)*(z*star w)*(M₁-M₂) := by unfold W M₂; ring
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add H' hMd).trans ?_)
    have H₁ := mul_le_mul_of_nonneg_left hP (show 0≤3*(X:ℝ) by positivity)
    have H₂ := mul_le_mul_of_nonneg_left hE (show 0≤(X:ℝ)*K by positivity)
    nlinarith only [H₁,H₂]
  have hh := hCumul f W (3+K) (by positivity) hPt hW hDy
  have hSum : (∑ p∈Finset.Icc 1 N,f p)=∑ p∈P,G p*star (F p) := by
    unfold P
    rw [Finset.sum_filter]
  rw [hSum] at hh
  exact hh.trans_eq (by ring)

#print axioms pratt_labels_depth_mixed_global_model
end
end Pratt
