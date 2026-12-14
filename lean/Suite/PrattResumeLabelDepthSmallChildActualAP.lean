import Suite.PrattResumeLabelDepthSmallChildPointwise
import Suite.PrattResumeLabelDepthMarkedRootRecursion
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1700000

theorem pratt_label_depth_small_child_actual_ap (H : PrattLabelsExternalH) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ u : ℝ in atTop,∀ q : ℕ,q.Prime→
      Real.log (q:ℝ)≤u/2 →
      ((((prattLabelExpPrimeCut u).filter (fun p=>q∈children p)).card:ℝ)/
        ((prattLabelExpPrimeCut u).card:ℝ))≤C/(q:ℝ) := by
  obtain ⟨K,hK,hM⟩:=pratt_label_depth_small_child_multiplier_prefix
  obtain ⟨v₀,hv₀⟩:=eventually_atTop.mp hM
  refine ⟨12*K,by positivity,?_⟩
  filter_upwards [pratt_labels_prime_count_real_lower H,eventually_ge_atTop (max 1 (2*v₀))] with u hNu hu q hq hqL
  let Q := prattLabelExpPrimeCut u
  let P := Q.filter (fun p=>q∈children p)
  let v := u-Real.log (q:ℝ)
  let M := (Finset.Icc 1 ⌊Real.exp v⌋₊).filter (fun m=>(m*q+1).Prime)
  have hUp : 0<u := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hu)
  have hV : u/2≤v := by unfold v; linarith
  have hVp : 0<v := (half_pos hUp).trans_le hV
  have hQp : (0:ℝ)<q := by exact_mod_cast hq.pos
  have hE : Real.exp v=Real.exp u/(q:ℝ) := by unfold v; rw [Real.exp_sub,Real.exp_log hQp]
  have hPC : (P.card:ℝ)≤M.card := by
    have hIm : P⊆M.image (fun m=>m*q+1) := by
      intro p hp
      obtain ⟨hp,hpc⟩:=Finset.mem_filter.mp hp
      obtain ⟨hpI,hpP⟩:=Finset.mem_filter.mp hp
      have hD : q∣p-1 := Nat.dvd_of_mem_primeFactors hpc
      obtain ⟨m,hm⟩:=hD
      have hEq : m*q+1=p := by have h := hpP.pos; rw [Nat.mul_comm,←hm]; omega
      have hm₀ : 1≤m := by
        by_contra! h
        have hm₀':m=0 := by omega
        simp [hm₀'] at hEq
        exact hpP.ne_one hEq.symm
      have hmN : (m:ℝ)≤Real.exp v := by
        rw [hE]
        apply (le_div_iff₀ hQp).mpr
        have hPN : (p:ℝ)≤Real.exp u := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hpI).2
        have H : m*q≤p := by omega
        exact (by exact_mod_cast H : (m:ℝ)*(q:ℝ)≤p).trans hPN
      exact Finset.mem_image.mpr ⟨m,Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hm₀,(Nat.le_floor_iff (Real.exp_pos _).le).mpr hmN⟩,hEq ▸ hpP⟩,hEq⟩
    exact_mod_cast (Finset.card_le_card hIm).trans Finset.card_image_le
  have hM' : (M.card:ℝ)≤K*Real.exp v/v := hv₀ v
    ((show v₀≤u/2 by linarith [(le_max_right (1:ℝ) (2*v₀)).trans hu]).trans hV) q hq
  have hC : (0:ℝ)<Q.card :=
    (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hNu
  change (P.card:ℝ)/(Q.card:ℝ)≤_
  refine (div_le_div_of_nonneg_right (hPC.trans hM') hC.le).trans ?_
  calc
    _≤ (K*Real.exp v/v)/(Real.exp u/(6*u)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hNu
    _ = (6*K/(q:ℝ))*(u/v) := by
      rw [hE]
      field_simp [hUp.ne',hVp.ne',hQp.ne',(Real.exp_pos _).ne'] <;> ring
    _≤_ := by
      have h₂ : u/v≤2 := (div_le_iff₀ hVp).mpr (by
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp hV)
      exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0≤6*K/(q:ℝ))).trans_eq (by ring)

#print axioms pratt_label_depth_small_child_actual_ap
end
end Pratt
