import Suite.PrattResumeLastException
import Suite.PrattContraction
import Suite.PrattResumeMultiplierScaleBounds

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1050000

theorem pratt_log_weight_lower_count (σ M : ℕ) (G : Finset ℕ)
    (hM : 2≤M) (hG : ∀ p∈G,2≤p ∧ p≤M) :
    (G.card:ℝ) ≤ ((M:ℝ)*(Real.log (M:ℝ))^σ)*(∑ p∈G,prattLogWeight σ p) := by
  have hMp : 0<(M:ℝ) := by exact_mod_cast (by omega : 0<M)
  have hML : 0<Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<M))
  let D := (M:ℝ)*(Real.log (M:ℝ))^σ
  have hD : 0<D := mul_pos hMp (pow_pos hML _)
  have hpoint (p : ℕ) (hp : p∈G) : 1/D≤prattLogWeight σ p := by
    obtain ⟨hp₁,hpM⟩:=hG p hp
    have hpp : 0<(p:ℝ) := by exact_mod_cast (by omega : 0<p)
    have hpl : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<p))
    have hpm : (p:ℝ)≤M := by exact_mod_cast hpM
    have H := Real.log_le_log hpp hpm
    unfold prattLogWeight D
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hpp (pow_pos hpl _))
      (mul_le_mul hpm (pow_le_pow_left₀ hpl.le H _) (by positivity) hMp.le)
  have H : (G.card:ℝ)*(1/D)≤∑ p∈G,prattLogWeight σ p := by
    simpa using (Finset.sum_le_sum hpoint)
  have H' := mul_le_mul_of_nonneg_right H hD.le
  have hEq : (G.card:ℝ)*(1/D)*D=(G.card:ℝ) := by field_simp
  rw [hEq] at H'
  exact H'.trans_eq (mul_comm _ _)

private theorem pratt_log_weight_pos (σ q : ℕ) (hq : 1<q) : 0<prattLogWeight σ q := by
  have hL : 0<Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast hq)
  have hQ : 0<(q:ℝ) := by exact_mod_cast (by omega : 0<q)
  unfold prattLogWeight
  positivity

/-- Good deep paths yield the theorem's genuine endpoint saving,
    with every path allowed to contribute and actual endpoints
    counted once. The path row bound is supplied by block contraction. -/
theorem pratt_deep_good_endpoint_mass (σ M : ℕ) (t : ℝ) (J : ℕ)
    (R Top : Finset ℕ) (S : ℕ→Finset (List ℕ))
    (endpt : ℕ→List ℕ→ℕ)
    (ht : 1≤t) (hM : 2≤M)
    (hR : ∀ q∈R,4≤q ∧ q≤M)
    (hS : ∀ q∈R,∀ w∈S q,2≤endpt q w)
    (hTop : ∀ p∈Top, ∃ q∈R,∃ w∈S q,J≤w.length ∧ endpt q w=p)
    (hRow : ∀ q∈R,
      ∑ w∈S q,t^w.length*prattLogWeight σ (endpt q w)/prattLogWeight σ q
        ≤2*(Real.log (q:ℝ))^(1/2:ℝ)) :
    ∑ p∈Top,prattLogWeight σ p≤
      (2*(Real.log (M:ℝ))^(1/2:ℝ)*(1+Real.log (M:ℝ)))/t^J := by
  classical
  let w := prattLogWeight σ
  let T (q : ℕ) := ((S q).filter (fun u=>J≤u.length)).image (endpt q)
  have hW (p : ℕ) : 0≤w p := by
    have HL : 0≤Real.log (p:ℝ) := by
      by_cases E : p=0
      · simp [E]
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr E)
    unfold w prattLogWeight
    positivity
  have hM0 : 0<Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<M))
  have hTop' : Top⊆R.biUnion T := by
    intro p hp
    obtain ⟨q,hq,u,hu,HJ,rfl⟩:=hTop p hp
    exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,HJ⟩,rfl⟩⟩
  have hT (p : ℕ) (hp : p∈R.biUnion T) : 0≤w p := hW p
  have HB : ∑ p∈Top,w p≤∑ q∈R,∑ p∈T q,w p := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hTop' (fun p _ _=>hW p)).trans ?_
    exact pratt_biUnion_nonneg_sum R T w hW
  apply (le_div_iff₀ (pow_pos (by linarith : 0<t) J)).mpr
  have HH (q : ℕ) (hq : q∈R) :
      t^J*(∑ p∈T q,w p)≤2*(Real.log (M:ℝ))^(1/2:ℝ)*(1/(q:ℝ)) := by
    have H : t^J*(∑ p∈T q,w p)≤∑ u∈S q,t^u.length*w (endpt q u) := by
      unfold T
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ u∈(S q).filter (fun u=>J≤u.length), t^J*w (endpt q u) :=
          Finset.sum_image_le_of_nonneg (g:=endpt q) (f:=fun p=>t^J*w p)
            (fun p _=>mul_nonneg (by positivity) (hW p))
        _ ≤ ∑ u∈(S q).filter (fun u=>J≤u.length),t^u.length*w (endpt q u) :=
          Finset.sum_le_sum (fun u hu=>mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ ht (Finset.mem_filter.mp hu).2) (hW _))
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun u _ _=>mul_nonneg (by positivity) (hW _))
    have hWq : 0<w q := pratt_log_weight_pos σ q (by have H := (hR q hq).1; omega)
    have HR : (∑ u∈S q,t^u.length*w (endpt q u))≤2*(Real.log (q:ℝ))^(1/2:ℝ)*w q := by
      have HI := hRow q hq
      rw [← Finset.sum_div] at HI
      exact (div_le_iff₀ hWq).mp HI
    have HqM : Real.log (q:ℝ)≤Real.log (M:ℝ) := Real.log_le_log
      (by exact_mod_cast (show 0<q by have H := (hR q hq).1; omega)) (by exact_mod_cast (hR q hq).2)
    have hlogq : 1≤Real.log (q:ℝ) := by
      have H := Real.log_le_log (by norm_num : (0:ℝ)<4) (show (4:ℝ)≤(q:ℝ) by exact_mod_cast (hR q hq).1)
      have H₂ := prattScale_half_le 0
      have H' : (1/2:ℝ)≤Real.log 2 := by simpa [prattScale] using H₂
      have E : Real.log 4=Real.log 2+Real.log 2 := by
        rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
      rw [E] at H
      linarith only [H,H']
    have hqpos : 0<(q:ℝ) := by exact_mod_cast (show 0<q by have H := (hR q hq).1; omega)
    have hwq : w q≤1/(q:ℝ) := by
      unfold w prattLogWeight
      have H := mul_le_mul_of_nonneg_left (one_le_pow₀ hlogq : (1:ℝ)≤(Real.log (q:ℝ))^σ) hqpos.le
      exact div_le_div_of_nonneg_left (by norm_num) hqpos (by simpa only [mul_one] using H)
    have Hlog := Real.rpow_le_rpow (zero_le_one.trans hlogq) HqM (by norm_num : (0:ℝ)≤1/2)
    have HB := mul_le_mul (mul_le_mul_of_nonneg_left Hlog (by norm_num : (0:ℝ)≤2)) hwq hWq.le (by positivity)
    exact H.trans (HR.trans HB)
  have HRsum : (∑ q∈R,1/(q:ℝ))≤1+Real.log (M:ℝ) := by
    have H := pratt_harmonic_multipliers_le_log R M 1 (by norm_num)
      (fun q hq=>⟨by have H := (hR q hq).1; omega,(hR q hq).2⟩)
    simpa only [one_mul] using H
  calc
    _ ≤ (∑ q∈R,∑ p∈T q,w p)*t^J := mul_le_mul_of_nonneg_right HB (by positivity)
    _ = ∑ q∈R,t^J*(∑ p∈T q,w p) := by rw [mul_comm,Finset.mul_sum]
    _ ≤ ∑ q∈R,2*(Real.log (M:ℝ))^(1/2:ℝ)*(1/(q:ℝ)) := Finset.sum_le_sum HH
    _ = (2*(Real.log (M:ℝ))^(1/2:ℝ))*(∑ q∈R,1/(q:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left HRsum (by positivity)

#print axioms pratt_log_weight_lower_count
#print axioms pratt_deep_good_endpoint_mass
end
end Pratt
