import Suite.PrattResumeEarlyRealDyad
import Suite.PrattResumeWeightedGridBudget

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem pratt_early_dyad_reciprocal_bound (σ : ℝ) (hσ : 0<σ)
    (q M : ℕ) (hq : q.Prime) (hM : 2≤M) :
    prattEarlyRealDyad σ q M≤(dyadicPrimeSuccessorCount M q:ℝ)/(M:ℝ) := by
  let S := (Finset.Ioc M (2*M)).filter (fun m=>(m*q+1).Prime)
  have hqR : (1:ℝ) < (q:ℝ) := by exact_mod_cast hq.one_lt
  have hq0 : (0:ℝ)<q := by linarith
  have hu := Real.log_pos hqR
  have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have H (m : ℕ) (hm : m∈S) : prattEarlyWeightRatio σ q (m*q+1)≤1/(M:ℝ) := by
    let r := m*q+1
    have hP := (Finset.mem_filter.mp hm).2
    have hmM := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
    have hMR : (M:ℝ)*(q:ℝ)≤(r:ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right q hmM.le).trans (Nat.le_add_right _ _)
    have hQMR : (q:ℝ)≤(M:ℝ)*(q:ℝ) := by
      exact (one_mul (q:ℝ)).symm.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1≤M by omega)) hq0.le)
    have hQR : (q:ℝ)≤r := hQMR.trans hMR
    have hLog := Real.log_le_log hq0 hQR
    have hUr := Real.rpow_le_rpow hu.le hLog hσ.le
    have hD : (M:ℝ)*((q:ℝ)*Real.log q^σ)≤(r:ℝ)*Real.log r^σ := by
      rw [← mul_assoc]
      exact mul_le_mul hMR hUr (Real.rpow_nonneg hu.le _) (by exact_mod_cast hP.pos.le)
    have hQ : 0<(q:ℝ)*Real.log q^σ := mul_pos hq0 (Real.rpow_pos_of_pos hu _)
    unfold prattEarlyWeightRatio prattEarlyRowWeight
    rw [div_div_eq_mul_div,div_one,mul_comm (1 / _),mul_one_div]
    apply (div_le_div_iff₀ (mul_pos (by exact_mod_cast hP.pos)
      (Real.rpow_pos_of_pos (hu.trans_le hLog) _)) hM0).mpr
    simpa only [one_mul,mul_comm ((q:ℝ)*Real.log q^σ)] using hD
  have hc : (S.card:ℝ)=(dyadicPrimeSuccessorCount M q:ℝ) := by
    unfold S dyadicPrimeSuccessorCount
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro m _
    split <;> simp_all
  exact (Finset.sum_le_sum H).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul,hc,mul_one_div])

/-- Near/middle dyadic grid budget retaining the actual length of the
band instead of paying the full 1/σ power integral. -/
theorem pratt_early_near_grid_budget (σ : ℝ) (hσ : 0<σ)
    (q : ℕ) (hq : q.Prime) (L x Y τ C : ℝ)
    (hL : 0<L) (hU : 1≤Real.log L) (hxU : 2*Real.log L≤x)
    (hx : 4*Real.log 2≤x) (hY0 : 0≤Y) (hY : Y≤2*L) (hτ : 0≤τ) (hC : 0≤C)
    (S : Finset ℕ) (hS : ∀ i∈S,x≤((i+1:ℕ):ℝ)*Real.log 2∧((i+1:ℕ):ℝ)*Real.log 2≤Y)
    (hRate : ∀ i∈S,
      let M : ℕ := 2^(i+1)
      let v := Real.log (M:ℝ)
      (dyadicPrimeSuccessorCount M q:ℝ)≤C*(M:ℝ)*
        ((1+(τ*L/Real.log L)/v)/L+1/(v*(1+Real.log (v/Real.log L))^2))) :
    (∑ i∈S,prattEarlyRealDyad σ q (2^(i+1)))≤C*
      (Y/(Real.log 2*L)+5*τ/Real.log 2+
        largeLinkLogPotential (Real.log L) (x/2)/Real.log 2) := by
  classical
  let l := Real.log 2
  let U := Real.log L
  let v (i : ℕ) := ((i+1:ℕ):ℝ)*l
  let H (i : ℕ) := τ/(U*v i)
  let B (i : ℕ) := 1/(v i*(1+Real.log (v i/U))^2)
  have hl0 : 0<l := Real.log_pos (by norm_num)
  have hl : (1/2:ℝ)≤l := by
    have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at hh
    unfold l
    linarith
  have hU0 : 0<U := by unfold U; linarith
  have hS2 (i : ℕ) (hi : i∈S) : v i≤2*L := (hS i hi).2.trans hY
  have hS1 (i : ℕ) (hi : i∈S) : x≤v i := (hS i hi).1
  have hCard : (S.card:ℝ)≤Y/l := by
    by_cases h : S.Nonempty
    · have hY0 : 0≤Y := by
        obtain ⟨i,hi⟩ := h
        exact (by unfold v; positivity : 0≤v i).trans (hS i hi).2
      let N := ⌊Y/l⌋₊
      have hi (i : ℕ) (hi : i∈S) : i+1≤N :=
        (Nat.le_floor_iff (div_nonneg hY0 hl0.le)).mpr ((le_div_iff₀ hl0).mpr (hS i hi).2)
      have hSub : S.image (fun i=>i+1)⊆Finset.Icc 1 N := by
        intro i hi'
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi'
        exact Finset.mem_Icc.mpr ⟨by omega,hi j hj⟩
      have hc := Finset.card_le_card hSub
      rw [Finset.card_image_of_injective _ (fun _ _ h=>Nat.succ.inj h)] at hc
      have hcN : S.card≤N := by simpa [Nat.card_Icc] using hc
      exact (by exact_mod_cast hcN : (S.card:ℝ)≤N).trans (Nat.floor_le (div_nonneg hY0 hl0.le))
    · have hZ : S=∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [hZ]
      simpa using div_nonneg hY0 hl0.le
  have hH : (∑ i∈S,H i)≤5*τ/l := by
    let N := ⌊4*L⌋₊
    have hN : (N:ℝ)≤4*L := Nat.floor_le (by positivity)
    have hTi : S.image (fun i : ℕ=>i+1)⊆Finset.Icc 1 N := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      have Hi := hS2 i hi
      have H' := mul_le_mul_of_nonneg_left hl (show 0≤((i+1:ℕ):ℝ) by positivity)
      have HH : ((i+1:ℕ):ℝ)≤4*L := by unfold v at Hi; linarith
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, (Nat.le_floor_iff (by positivity)).mpr HH⟩
    calc
      _ = ∑ j∈S.image (fun i : ℕ=>i+1),τ/(Real.log L*(((j:ℕ):ℝ)*l)) :=
        by rw [Finset.sum_image (fun _ _ _ _ h=>Nat.succ.inj h)]
      _ ≤ ∑ j∈Finset.Icc 1 N,τ/(Real.log L*(((j:ℕ):ℝ)*l)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hTi (fun _ _ _=>by positivity)
      _ ≤ _ := pratt_middle_harmonic_threshold τ L l N hτ hL hl0 hU hN
  have hB : (∑ i∈S,B i)≤largeLinkLogPotential U (x/2)/l :=
    pratt_log_grid_tail S l x U hl0 hU0 hxU hx hS1
  have hR (i : ℕ) (hi : i∈S) : prattEarlyRealDyad σ q (2^(i+1)) ≤ C*(1/L+H i+B i) := by
    let M : ℕ := 2^(i+1)
    have hM : 2≤M := by
      unfold M
      simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1 ≤ i+1 by omega))
    have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
    have hv0 : 0<v i := by unfold v; positivity
    have hLog : Real.log (M:ℝ)=v i := by unfold v l M; rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have HH := hRate i hi
    change (dyadicPrimeSuccessorCount M q:ℝ)≤C*(M:ℝ)*
        ((1+(τ*L/U)/Real.log (M:ℝ))/L+
          1/(Real.log (M:ℝ)*(1+Real.log (Real.log (M:ℝ)/U))^2)) at HH
    rw [hLog] at HH
    apply (pratt_early_dyad_reciprocal_bound σ hσ q M hq hM).trans
    apply (div_le_iff₀ hM0).mpr
    refine HH.trans_eq ?_
    unfold H B
    field_simp [hL.ne',hU0.ne',hv0.ne']
    <;> ring
  calc
    _ ≤ ∑ i∈S,C*(1/L+H i+B i) := Finset.sum_le_sum hR
    _ = C*((S.card:ℝ)/L+(∑ i∈S,H i)+(∑ i∈S,B i)) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      rw [← div_div]
      exact add_le_add (add_le_add (div_le_div_of_nonneg_right hCard hL.le) hH) hB

#print axioms pratt_early_near_grid_budget
end
end Pratt
