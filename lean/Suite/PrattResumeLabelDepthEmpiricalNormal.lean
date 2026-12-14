import Suite.PrattResumeLabelDepthJointInProbability
import Suite.PrattResumeLabelDepthPoissonWeakNormal
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2700000

def prattLabelCentralEmpiricalMean (f : ℝ→ℂ) (T : ℝ) (p : ℕ) : ℂ :=
  ∑' q,∑' j,((prattLabelDepthRelativeOccurrence p q j/
    (labelCost (fun _=>1) p/Real.log (p:ℝ)):ℝ):ℂ)*f (((j:ℝ)-T)/Real.sqrt T)

theorem pratt_label_depth_empirical_test_tv (c : ℕ→ℝ) (hc : ∀ q,0≤c q)
    (hC : Summable c) (hC₁ : 0<∑' q,c q) (p : ℕ) (T : ℝ) (hT : 0≤T)
    (f : ℝ→ℂ) (N : ℝ) (hN : 0≤N) (hF : ∀ x,‖f x‖≤N) :
    ‖prattLabelCentralEmpiricalMean f T p-prattLabelPoissonCentralMean f T‖≤
        N*prattLabelDepthNormalizedJointError c T p := by
  let S := labelCost (fun _=>1) p/Real.log (p:ℝ)
  let C := ∑' q,c q
  let a (w : ℕ×ℕ) := prattLabelDepthRelativeOccurrence p w.1 w.2/S
  let b (w : ℕ×ℕ) := (c w.1/C)*prattLabelPoisson T w.2
  let y (j : ℕ) := f (((j:ℝ)-T)/Real.sqrt T)
  have hS : 0≤S := by
    unfold S
    rw [←(pratt_label_depth_relative_total_mass p).2]
    exact tsum_nonneg (fun q=>div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  have ha (w : ℕ×ℕ) : 0≤a w :=
    div_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) hS
  have hb (w : ℕ×ℕ) : 0≤b w :=
    mul_nonneg (div_nonneg (hc w.1) hC₁.le) ((pratt_label_depth_poisson_mass T hT).1 w.2)
  have hA (q : ℕ) : (∑' j,a (q,j))=prattLabelRelativeOccurrence p q/S := by
    change (∑' j,prattLabelDepthRelativeOccurrence p q j/S)=_
    rw [tsum_div_const,(pratt_label_depth_joint_fiber p q).2]
  have hB (q : ℕ) : (∑' j,b (q,j))=c q/C := by
    change (∑' j,(c q/C)*prattLabelPoisson T j)=_
    rw [tsum_mul_left,(pratt_label_depth_poisson_hasSum T).tsum_eq,mul_one]
  have hAS : Summable a :=
    (summable_prod_of_nonneg ha).mpr ⟨fun q=>(pratt_label_depth_joint_fiber p q).1.div_const S,
      by simpa only [hA] using (pratt_label_depth_relative_total_mass p).1.div_const S⟩
  have hBS : Summable b :=
    (summable_prod_of_nonneg hb).mpr ⟨fun q=>by
      change Summable (fun j=>(c q/C)*prattLabelPoisson T j)
      exact (pratt_label_depth_poisson_hasSum T).summable.mul_left (c q/C),
      by simpa only [hB] using hC.div_const C⟩
  let F (w : ℕ×ℕ) := (a w:ℂ)*y w.2
  let G (w : ℕ×ℕ) := (b w:ℂ)*y w.2
  let V (w : ℕ×ℕ) := |a w-b w|
  have hFS : Summable F := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun w=>?_ ) (hAS.mul_left N)
    unfold F
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha w)]
    exact (mul_le_mul_of_nonneg_left (hF _) (ha w)).trans_eq (mul_comm _ _)
  have hGS : Summable G := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun w=>?_ ) (hBS.mul_left N)
    unfold G
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb w)]
    exact (mul_le_mul_of_nonneg_left (hF _) (hb w)).trans_eq (mul_comm _ _)
  have hV : Summable V := Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun w=>by
    simpa only [V,abs_of_nonneg (ha w),abs_of_nonneg (hb w)] using abs_sub (a w) (b w)) (hAS.add hBS)
  have hP (w : ℕ×ℕ) : ‖F w-G w‖≤N*V w := by
    unfold F G V
    rw [←sub_mul,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hF _) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hF' : (∑' w,F w)=prattLabelCentralEmpiricalMean f T p := by
    rw [hFS.tsum_prod]
    rfl
  have hG' : (∑' w,G w)=prattLabelPoissonCentralMean f T := by
    rw [hGS.tsum_prod]
    have he (q : ℕ) : (∑' j,G (q,j))=((c q/C:ℝ):ℂ)*prattLabelPoissonCentralMean f T := by
      unfold prattLabelPoissonCentralMean
      rw [←tsum_mul_left]
      apply tsum_congr
      intro j
      change ((((c q/C)*prattLabelPoisson T j:ℝ):ℂ))*y j=
        ((c q/C:ℝ):ℂ)*((prattLabelPoisson T j:ℂ)*y j)
      rw [Complex.ofReal_mul,mul_assoc]
    simp_rw [he,tsum_mul_right,←Complex.ofReal_tsum,tsum_div_const]
    have hCpos : C≠0 := hC₁.ne'
    rw [show (∑' q,c q)=C by rfl,div_self hCpos,Complex.ofReal_one,one_mul]
  have hV' : (∑' w,V w)=prattLabelDepthNormalizedJointError c T p := by
    rw [hV.tsum_prod]
    rfl
  rw [←hF',←hG',←hV',←hFS.tsum_sub hGS]
  exact (norm_tsum_le_tsum_norm (hFS.sub hGS).norm).trans
    (((hFS.sub hGS).norm.tsum_le_tsum hP (hV.mul_left N)).trans_eq (by rw [tsum_mul_left]))

theorem pratt_labels_depth_normal_weak_in_probability (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hc : ∀ q,0≤c q) (hC : Summable c) (hC₁ : 0<∑' q,c q)
    (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (f : ℝ→ℂ) (hf : Continuous f) (N : ℝ) (hN : 0≤N) (hF : ∀ x,‖f x‖≤N)
    (e : ℝ) (he : 0<e) :
    Tendsto (fun x : ℝ=>
      let P := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
      ((P.filter (fun p=>e<‖prattLabelCentralEmpiricalMean f (Real.log (Real.log x)) p-
        prattLabelNormalMean f‖)).card:ℝ)/(P.card:ℝ)) atTop (𝓝 0) := by
  let P (x : ℝ) := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  let T (x : ℝ) := Real.log (Real.log x)
  have hTime : Tendsto T atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hCLT := (tendsto_iff_norm_sub_tendsto_zero.mp
    (pratt_label_depth_poisson_weak_normal f hf N hN hF)).comp hTime
  have hJ := pratt_labels_depth_joint_normalized_source H c hc hC hC₁ hTc
  have hD := (hJ.const_mul N).add hCLT
  have hUp := (hD.div_const e)
  simp only [mul_zero,zero_add,zero_div] at hUp
  apply squeeze_zero' (Eventually.of_forall (fun _=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) ?_ hUp
  filter_upwards [hTime.eventually (eventually_ge_atTop (0:ℝ)),eventually_ge_atTop (2:ℝ)] with x hxT hx
  have hp₂ : 2∈P x := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨by norm_num,(Nat.le_floor_iff (by linarith)).mpr hx⟩,Nat.prime_two⟩
  have hN₀ : 0<((P x).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨2,hp₂⟩
  let Z (p : ℕ) := ‖prattLabelCentralEmpiricalMean f (T x) p-prattLabelNormalMean f‖
  refine (pratt_label_depth_finite_markov (P x) Z (fun _ _=>norm_nonneg _) e he).trans ?_
  have hPt (p : ℕ) : Z p≤N*prattLabelDepthNormalizedJointError c (T x) p+
    ‖prattLabelPoissonCentralMean f (T x)-prattLabelNormalMean f‖ := by
    unfold Z
    rw [show prattLabelCentralEmpiricalMean f (T x) p-prattLabelNormalMean f=
      (prattLabelCentralEmpiricalMean f (T x) p-prattLabelPoissonCentralMean f (T x))+
      (prattLabelPoissonCentralMean f (T x)-prattLabelNormalMean f) by ring]
    exact (norm_add_le _ _).trans (add_le_add_right
      (pratt_label_depth_empirical_test_tv c hc hC hC₁ p (T x) hxT f N hN hF) _)
  have hS := Finset.sum_le_sum (fun p (_ : p∈P x)=>hPt p)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hS
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hS hN₀.le) he.le).trans_eq ?_
  change _=(N*((∑ p∈P x,prattLabelDepthNormalizedJointError c (T x) p)/((P x).card:ℝ))+
    ‖prattLabelPoissonCentralMean f (T x)-prattLabelNormalMean f‖)/e
  field_simp [hN₀.ne']
  <;> ring

#print axioms pratt_label_depth_empirical_test_tv
#print axioms pratt_labels_depth_normal_weak_in_probability
end
end Pratt
