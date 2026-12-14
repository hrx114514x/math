import Suite.PrattResumeLabelDepthOrderedSamplingWeight
import Suite.PrattResumeLabelDepthSamplingCollision
import Suite.PrattResumeLabelDepthMarkedMassMarginal
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

def prattLabelMarkedSingleCutMass (δ u : ℝ) (q : ℕ) : ℝ :=
  if δ≤prattLabelChildMass u q then prattLabelChildMass u q/((q:ℝ)-1) else 0

theorem pratt_label_depth_sampling_collision_model (k : ℕ) (δ u M : ℝ)
    (hδ : 0<δ) (hu : 1≤u) (hM : 0≤M) (W : PrattPrimeTuple (prattLabelExpPrimeCut u) k→ℝ)
    (hW : ∀ f,|W f|≤M) :
    let Q := prattLabelExpPrimeCut u
    let V := fun f=>prattLabelTupleCutWeight δ u W f/((∏ i,((f i).val-1:ℕ):ℕ):ℝ)
    |(∑ f,V f)-(∑ f∈prattPrimeTupleDistinct Q k,V f)|≤
      (M/δ^k)*((k:ℝ)^2*(2*Real.exp (-(δ*u)))*
         (1+(prattLabelMertensError+4*(∑' n : ℕ,1/(n:ℝ)^(3/2:ℝ))))^(k-1)) := by
  dsimp only
  let Q := prattLabelExpPrimeCut u
  let V (f : PrattPrimeTuple Q k) := prattLabelTupleCutWeight δ u W f/((∏ i,((f i).val-1:ℕ):ℕ):ℝ)
  let J := prattLabelMertensError+4*(∑' n : ℕ,1/(n:ℝ)^(3/2:ℝ))
  let w (q : {q : ℕ // q∈Q}) := prattLabelMarkedSingleCutMass δ u q.val
  have hu₀ : 0<u := by linarith
  have hQ (q : {q : ℕ // q∈Q}) : q.val.Prime := (Finset.mem_filter.mp q.property).2
  have hq₂ (q : {q : ℕ // q∈Q}) : (2:ℝ)≤q.val := by exact_mod_cast (hQ q).two_le
  have ht (q : {q : ℕ // q∈Q}) : 0≤prattLabelChildMass u q.val := by
    unfold prattLabelChildMass
    exact div_nonneg (Real.log_nonneg (by linarith [hq₂ q])) hu₀.le
  have hw₀ (q) : 0≤w q := by
    unfold w prattLabelMarkedSingleCutMass
    split_ifs
    · exact div_nonneg (ht q) (by linarith [hq₂ q])
    · exact le_rfl
  have hw (q) : w q≤2*Real.exp (-(δ*u)) := by
    unfold w prattLabelMarkedSingleCutMass
    split_ifs with H
    · have hL : (q.val:ℝ)≤Real.exp u := (Nat.le_floor_iff (Real.exp_pos _).le).mp
        ((Finset.mem_Icc.mp (Finset.mem_filter.mp q.property).1).2)
      have hU : prattLabelChildMass u q.val≤1 := by
        unfold prattLabelChildMass
        apply (div_le_iff₀ hu₀).mpr
        simpa only [one_mul,Real.log_exp] using Real.log_le_log (by linarith [hq₂ q]) hL
      have hL' : Real.exp (δ*u)≤(q.val:ℝ) := by
        unfold prattLabelChildMass at H
        have HH := Real.exp_le_exp.mpr ((le_div_iff₀ hu₀).mp H)
        simpa only [Real.exp_log (show (0:ℝ)<q.val by linarith [hq₂ q])] using HH
      calc
        _ ≤ 1/((q.val:ℝ)-1) := div_le_div_of_nonneg_right hU (by linarith [hq₂ q])
        _ ≤ 2/(q.val:ℝ) := by
          apply (div_le_div_iff₀ (by linarith [hq₂ q]) (by linarith [hq₂ q])).mpr
          linarith [hq₂ q]
        _ ≤ _ := by
          rw [Real.exp_neg,←div_eq_mul_inv]
          exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hL'
    · positivity
  have hJ : 0≤J := add_nonneg pratt_label_mertens_error_nonneg
    (mul_nonneg (by norm_num) (tsum_nonneg (fun _=>by positivity)))
  have hSum : (∑ q,w q)≤1+J := by
    have H : (∑ q,w q)≤∑ q : {q : ℕ // q∈Q},prattLabelChildMass u q.val/((q.val:ℝ)-1) := by
      apply Finset.sum_le_sum
      intro q _
      unfold w prattLabelMarkedSingleCutMass
      split_ifs
      · exact le_rfl
      · exact div_nonneg (ht q) (by linarith [hq₂ q])
    refine H.trans ?_
    rw [Finset.univ_eq_attach,Finset.sum_attach Q (fun q : ℕ=>prattLabelChildMass u q/((q:ℝ)-1))]
    simp_rw [prattLabelChildMass,show ∀ (b : ℝ) (q : ℕ),b/u/((q:ℝ)-1)=
      b/((q:ℝ)-1)/u by intros; ring,←Finset.sum_div]
    change (∑ q∈Q,Real.log (q:ℝ)/((q:ℝ)-1))/u≤1+J
    apply (div_le_iff₀ hu₀).mpr
    have h := (abs_le.mp (pratt_label_marked_log_mass_prefix u hu)).2
    change (∑ q∈Q,Real.log (q:ℝ)/((q:ℝ)-1))-u≤J at h
    have hA : (∑ q∈Q,Real.log (q:ℝ)/((q:ℝ)-1))≤u+J := by linarith only [h]
    have hB : J≤J*u := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu hJ
    exact hA.trans ((add_le_add_left hB u).trans_eq (show u+J*u=(1+J)*u by ring))
  have hPoint (f : PrattPrimeTuple Q k) : |V f|≤(M/δ^k)*(∏ i,w (f i)) := by
    unfold V
    by_cases hf : ∀ i,δ≤prattLabelTupleMass u f i
    · have hD (i : Fin k) : 0<((f i).val-1:ℕ) := Nat.sub_pos_of_lt (hQ (f i)).one_lt
      have hDD : (0:ℝ)<((∏ i,((f i).val-1:ℕ):ℕ):ℝ) := by
        exact_mod_cast Finset.prod_pos (fun i _=>hD i)
      rw [abs_div,abs_of_pos hDD]
      refine (div_le_div_of_nonneg_right
        (pratt_label_depth_tuple_sampling_product_bound (fun q hq=>hQ ⟨q,hq⟩)
          δ u M hδ hu₀ hM W f (hW f)) hDD.le).trans_eq ?_
      rw [Nat.cast_prod,mul_div_assoc,←Finset.prod_div_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp only [w,prattLabelMarkedSingleCutMass,prattLabelTupleMass] at hf ⊢
      rw [if_pos (hf i),Nat.cast_sub (hQ (f i)).one_lt.le,Nat.cast_one]
    · rw [prattLabelTupleCutWeight,if_neg (fun h=>hf h.1),zero_div,abs_zero]
      exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _=>hw₀ (f i)))
  have he : (∑ f,V f)-(∑ f∈prattPrimeTupleDistinct Q k,V f)=
      ∑ f∈Finset.univ.filter (fun f : PrattPrimeTuple Q k=>¬Function.Injective f),V f := by
    unfold prattPrimeTupleDistinct
    have H := Finset.sum_filter_add_sum_filter_not (s:=Finset.univ)
      (fun f : PrattPrimeTuple Q k=>Function.Injective f) V
    linarith only [H]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs V _).trans ?_
  refine (Finset.sum_le_sum (fun f _=>hPoint f)).trans ?_
  rw [←Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left
    ((pratt_label_sampling_collision_mass k w (2*Real.exp (-(δ*u))) hw₀ hw (by positivity)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>hw₀ _)) hSum _) (by positivity))) (by positivity)

#print axioms pratt_label_depth_sampling_collision_model
end
end Pratt
