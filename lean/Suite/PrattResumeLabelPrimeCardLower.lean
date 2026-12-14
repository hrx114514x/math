import Suite.PrattResumeLabelMarkedLawSource
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2200000

theorem pratt_labels_prime_window_lower (H : PrattLabelsExternalH) :
    ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
      (X:ℝ)/(2*U)≤(((Finset.Icc (X+1) (2*X)).filter Nat.Prime).card:ℝ) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_marked_divisors_source H (1/4) 2
    (by norm_num) (by norm_num) (by norm_num)
  let w (d:ℕ) : ℝ := if d=2 then 1 else 0
  let L := Real.log 2
  have hL : L≤1 := by unfold L; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hT₁ : Tendsto (fun U:ℝ=>K*U^(-(1:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).const_mul K
  have hT₂ : Tendsto (fun U:ℝ=>K*U^(-(1/4:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).const_mul K
  filter_upwards [HK,hLog.eventually (eventually_ge_atTop (4:ℝ)),
    hLog.eventually (hT₁.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/4))),
    hLog.eventually (hT₂.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/4))),
    eventually_ge_atTop (2:ℕ)] with X HX hU hT₁ hT₂ hX
  dsimp only
  let U := Real.log (X:ℝ)
  let P := (Finset.Icc (X+1) (2*X)).filter Nat.Prime
  change 4≤U at hU
  have hU₀ : 0<U := by linarith
  have hX₀ : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hS : Real.sqrt U≤U/2 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · linarith
    · nlinarith only [mul_nonneg (show 0≤U by linarith) (show 0≤U-4 by linarith)]
  have hD : 2∈prattLabelSourceCutoff X := by
    refine Finset.mem_Icc.mpr ⟨by norm_num,Nat.le_floor ?_⟩
    change (2:ℝ)≤(X:ℝ)*Real.exp (-Real.sqrt U)
    rw [←Real.exp_log hX₀,←Real.exp_add]
    calc
      _ = Real.exp L := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by change L≤U-Real.sqrt U; linarith)
  have hW (n : ℕ) : |w n|≤U^3 := by
    have h₁ : 1≤U^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) (show 1≤U by linarith) 3]
    unfold w
    split_ifs <;> simp [h₁,show 0≤U^3 by positivity]
  have hSup (n : ℕ) (hn : w n≠0) : n∈prattLabelSourceCutoff X ∧ prattLabelSourceShape n := by
    have hn' : n=2 := by by_contra h; exact hn (if_neg h)
    subst n
    exact ⟨hD,Or.inl Nat.prime_two⟩
  have hR := HX w hW hSup
  have hP (p : ℕ) (hp : p∈P) : 2∈(p-1).divisors := by
    obtain ⟨hI,hpP⟩:=Finset.mem_filter.mp hp
    have hL := (Finset.mem_Icc.mp hI).1
    have hp₂ : p≠2 := by omega
    exact Nat.mem_divisors.mpr ⟨by
      obtain ⟨k,hk⟩ := hpP.odd_of_ne_two hp₂
      exact ⟨k,by omega⟩,by omega⟩
  have hSc : (∑ p∈P,∑ d∈(p-1).divisors,w d)=(P.card:ℝ) := by
    calc
      _ = ∑ _p∈P,(1:ℝ) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_eq_single 2]
        · simp [w]
        · intro n _ hn
          simp [w,hn]
        · intro h
          exact (h (hP p hp)).elim
      _ = _ := by simp
  have hM : (∑ d∈prattLabelSourceCutoff X,w d/(d.totient:ℝ))=1 := by
    rw [Finset.sum_eq_single 2]
    · simp [w,Nat.totient_prime Nat.prime_two]
    · intro n _ hn
      simp [w,hn]
    · intro h
      exact (h hD).elim
  have hE : (∑ d∈prattLabelSourceCutoff X,|w d|/((d:ℝ)*Real.log ((X:ℝ)/d)))=
      1/(2*(U-L)) := by
    rw [Finset.sum_eq_single 2]
    · simp [w,Real.log_div hX₀.ne' (by norm_num : (2:ℝ)≠0),U,L]
    · intro n _ hn
      simp [w,hn]
    · intro h
      exact (h hD).elim
  change |(∑ p∈P,∑ d∈(p-1).divisors,w d)-(X:ℝ)/U*(∑ d∈prattLabelSourceCutoff X,w d/(d.totient:ℝ))|≤_ at hR
  rw [hSc,hM,mul_one,hE] at hR
  have hRecip : 1/(2*(U-L))≤1/U :=
    one_div_le_one_div_of_le hU₀ (by linarith)
  have h₁ : K*(X:ℝ)*U^(-(2:ℝ))≤(X:ℝ)/(4*U) := by
    change K*U^(-(1:ℝ))<1/4 at hT₁
    calc
      _ = (K*U^(-(1:ℝ)))*((X:ℝ)/U) := by
        rw [show -(2:ℝ)=(-1:ℝ)+(-1:ℝ) by norm_num,Real.rpow_add hU₀,
          Real.rpow_neg hU₀.le,Real.rpow_one]
        ring
      _ ≤ (1/4)*((X:ℝ)/U) := mul_le_mul_of_nonneg_right hT₁.le (by positivity)
      _ = _ := by ring
  have h₂ : K*((X:ℝ)*U^(-(1/4:ℝ))*(1/(2*(U-L))))≤(X:ℝ)/(4*U) := by
    change K*U^(-(1/4:ℝ))<1/4 at hT₂
    calc
      _ ≤ K*((X:ℝ)*U^(-(1/4:ℝ))*(1/U)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRecip (by positivity)) hK.le
      _ = (K*U^(-(1/4:ℝ)))*((X:ℝ)/U) := by ring
      _ ≤ (1/4)*((X:ℝ)/U) := mul_le_mul_of_nonneg_right hT₂.le (by positivity)
      _ = _ := by ring
  have hAbs := neg_le_of_abs_le hR
  change (X:ℝ)/(2*U)≤(P.card:ℝ)
  have hHalf : (X:ℝ)/(2*U)=2*((X:ℝ)/(4*U)) := by ring
  have hFull : (X:ℝ)/U=4*((X:ℝ)/(4*U)) := by ring
  linarith only [hAbs,h₁,h₂,hHalf,hFull]

#print axioms pratt_labels_prime_window_lower
end
end Pratt
