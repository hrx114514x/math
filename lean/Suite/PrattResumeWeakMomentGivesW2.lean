import Suite.PrattResumeW2NullQuantizer

namespace Pratt
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal Classical
noncomputable section

/-- On the line, weak convergence with converging quadratic moments
implies convergence for the genuine infimum squared transport cost.
The proof constructs a finite continuity-set grid rather than assuming
an optimal coupling or invoking a Wasserstein topology axiom. -/
theorem pratt_weak_moments_imply_squared_W₂ {ι : Type*} {l : Filter ι}
    (μ : ι→ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (W : Tendsto μ l (𝓝 ν))
    (Iμ : ∀ n,Integrable (fun x : ℝ=>x^2) (μ n:Measure ℝ))
    (Iν : Integrable (fun x : ℝ=>x^2) (ν:Measure ℝ))
    (M : Tendsto (fun n=>∫ x : ℝ,x^2 ∂(μ n:Measure ℝ)) l
      (𝓝 (∫ x : ℝ,x^2 ∂(ν:Measure ℝ)))) :
    Tendsto (fun n=>prattSquaredW₂ (μ n:Measure ℝ) (ν:Measure ℝ)) l (𝓝 0) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    exact Eventually.of_forall fun n=>ha.trans_le (Real.sInf_nonneg (by
      intro z hz
      obtain ⟨η,_,_,_,_,E⟩ := hz
      rw [E]
      exact integral_nonneg fun _=>sq_nonneg _))
  · intro ε hε
    let δ : ℝ := min 1 (ε/64)
    have d0 : 0<δ := lt_min (by norm_num) (by positivity)
    have dd : δ^2≤ε/64 := by
      have d1 : δ≤1 := min_le_left _ _
      have de : δ≤ε/64 := min_le_right _ _
      nlinarith only [mul_nonneg d0.le (sub_nonneg.mpr d1),de]
    obtain ⟨r,hr,hTail⟩ := pratt_weak_second_moment_tail_uniform μ ν W Iμ Iν M (ε/64)
      (by positivity)
    let R := 2*r
    have hR : 0<R := by dsimp [R]; positivity
    obtain ⟨Q⟩ := pratt_null_quantizer_exists ν R δ hR d0
    letI : Fintype Q.I := Q.finite
    letI : MeasurableSpace Q.I := ⊤
    letI : MeasurableSingletonClass Q.I := ⟨fun i=>by simp⟩
    have ht : Measurable Q.t := measurable_to_countable' Q.measurableFibers
    have hMesh (x : ℝ) (hx : |x|≤R) : |x-Q.z (Q.t x)|≤δ := Q.rounds x (abs_le.mp hx)
    have T := pratt_mesh_weight_variation_tendsto μ ν Q.t W Q.nullFibers
    let c : ℝ := (2*R)^2
    have c0 : 0<c := by dsimp [c]; positivity
    have E := T.eventually (Iio_mem_nhds (show 0<ε/(8*c) by positivity))
    filter_upwards [hTail,E] with n hn hv
    have hMono (p : Measure ℝ) (Ip : Integrable (fun x : ℝ=>x^2) p) :
        (∫ x in {x : ℝ | R < |x|},x^2 ∂p)≤(∫ x in {x : ℝ | 2*r≤|x|},x^2 ∂p) :=
      setIntegral_mono_set Ip.integrableOn (Eventually.of_forall fun x=>sq_nonneg x)
        (Eventually.of_forall fun x hx=>le_of_lt hx)
    have A := (hMono (μ n:Measure ℝ) (Iμ n)).trans hn.1
    have B := (hMono (ν:Measure ℝ) Iν).trans hn.2
    have L := pratt_W₂_le_quantized_grid (μ n:Measure ℝ) (ν:Measure ℝ) Q.t ht Q.z R δ hR d0.le
      Q.span hMesh (Iμ n) Iν
    have V : c*(∑ i,|prattQuantizerWeights (μ n:Measure ℝ) Q.t i-
                               prattQuantizerWeights (ν:Measure ℝ) Q.t i|)/2<ε/16 := by
      have V0 := (lt_div_iff₀ (show 0<8*c by positivity)).mp hv
      rw [div_lt_iff₀ (by norm_num : 0<(2:ℝ))]
      nlinarith only [V0]
    change prattSquaredW₂ _ _ <
       ε
    have Lv : (2*R)^2*(∑ i,|prattQuantizerWeights (μ n:Measure ℝ) Q.t i-
                               prattQuantizerWeights (ν:Measure ℝ) Q.t i|)/2<ε/16 := V
    linarith only [L,Lv,dd,A,B,hε]

end
end Pratt

#print axioms Pratt.pratt_weak_moments_imply_squared_W₂
