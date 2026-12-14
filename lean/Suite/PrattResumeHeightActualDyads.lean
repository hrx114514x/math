import Suite.PrattResumeHeightEndpointNumeric

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1900000

theorem pratt_actual_dyadic_roots_mass (σ Y M : ℕ) (E : Finset ℕ)
    (C T c K : ℝ) (hY : 4≤Y) (hL : 1≤Real.log (M:ℝ))
    (hC : 1≤C) (hT : 4≤T) (hLT : 1≤Real.log T) (hCL : C*Real.log T≤T)
    (hc : 0≤c) (hK : 0≤K) (hCut : Real.exp (C*T*Real.log T)≤Y)
    (hE : ∀ q∈E,Y≤q ∧ q≤M)
    (hBand : ∀ i : ℕ, C*T*Real.log T-Real.log 2≤(i:ℝ)*Real.log 2 →
      (((E.filter (fun q=>(2:ℕ)^i<q ∧ q≤(2:ℕ)^(i+1))).card):ℝ)≤
      K*(2:ℝ)^i*Real.exp (-c*((i:ℝ)*Real.log 2)/Real.log ((i:ℝ)*Real.log 2))) :
    (∑ p∈E,prattLogWeight σ p) ≤ (3*K)*Real.log (M:ℝ)*Real.exp (-(c*C/4)*T) := by
  classical
  let V := C*T*Real.log T-Real.log 2
  let I : Finset ℕ := (Finset.range (Nat.log 2 M+1)).filter (fun i : ℕ=>V≤(i:ℝ)*Real.log 2)
  let B (i : ℕ) := E.filter (fun q=>(2:ℕ)^i<q ∧ q≤(2:ℕ)^(i+1))
  have hMp : 0<M := by
    by_cases H : M=0
    · norm_num [H] at hL
    · omega
  have h₂ : Real.log 2≤1 := by linarith [Real.log_two_lt_d9]
  have hW : 4≤C*T*Real.log T := by
    have hA := mul_le_mul_of_nonneg_right hC (show 0≤T by positivity)
    have hB := mul_le_mul_of_nonneg_left hLT (show 0≤C*T by positivity)
    linarith
  have hV : Real.exp 1≤V := by dsimp [V]; linarith [Real.exp_one_lt_d9]
  have hCov : E⊆I.biUnion B := by
    intro q hq
    obtain ⟨h₁,h₂'⟩:=hE q hq
    let i := Nat.log 2 (q-1)
    have hN : 0<q-1 := by omega
    have hl : (2:ℕ)^i≤q-1 := Nat.pow_log_le_self 2 hN.ne'
    have hg : q-1<(2:ℕ)^(i+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) _
    have hqb : q≤(2:ℕ)^(i+1) := by omega
    have hi : i≤Nat.log 2 M := Nat.log_mono_right (by omega)
    have hp : Real.exp (C*T*Real.log T)≤(2:ℝ)^(i+1) :=
      hCut.trans (by exact_mod_cast h₁.trans hqb)
    have HE := Real.log_le_log (Real.exp_pos _) hp
    rw [Real.log_exp,Real.log_pow] at HE
    push_cast at HE
    have hV_i : V≤(i:ℝ)*Real.log 2 := by dsimp [V]; nlinarith only [HE]
    have hIm : i∈I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hV_i⟩
    have hBm : q∈B i := Finset.mem_filter.mpr ⟨hq,lt_of_le_of_lt hl (by omega),hqb⟩
    exact Finset.mem_biUnion.mpr ⟨i,hIm,hBm⟩
  have hBound := pratt_dyadic_exception_mass σ E I B V K c hV hK hc hCov
    (fun i hi=>(Finset.mem_filter.mp hi).2)
    (fun i _ q hq=>⟨hY.trans (hE q (Finset.mem_filter.mp hq).1).1,
      (Finset.mem_filter.mp hq).2.1.le⟩)
    (fun i hi=>hBand i (Finset.mem_filter.mp hi).2)
  have hN : (I.card:ℝ)≤3*Real.log (M:ℝ) := by
    have h1 : (I.card:ℝ)≤(Nat.log 2 M:ℝ)+1 := by
      have h := Finset.card_le_card (Finset.filter_subset (fun i : ℕ=>V≤(i:ℝ)*Real.log 2)
        (Finset.range (Nat.log 2 M+1)))
      rw [Finset.card_range] at h
      exact_mod_cast h
    have h2 : (Nat.log 2 M:ℝ)*Real.log 2≤Real.log (M:ℝ) := by
      have h' : (2:ℝ)^Nat.log 2 M≤(M:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hMp.ne'
      have hh := Real.log_le_log (by positivity : 0<(2:ℝ)^Nat.log 2 M) h'
      rwa [Real.log_pow] at hh
    have h3 : (Nat.log 2 M:ℝ)*(1/2:ℝ)≤(Nat.log 2 M:ℝ)*Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity)
    nlinarith only [h1,h2,h3,hL]
  have hRat := pratt_large_cutoff_numeric C T hC (by linarith) hLT hCL
  change C*T/4≤V/Real.log V at hRat
  have hExp : Real.exp (-c*V/Real.log V)≤Real.exp (-(c*C/4)*T) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonpos_left hRat (neg_nonpos.mpr hc)
    convert hh using 1 <;> ring
  calc
    _ ≤ K*(I.card:ℝ)*Real.exp (-c*V/Real.log V) := hBound
    _ ≤ (K*(3*Real.log (M:ℝ)))*Real.exp (-(c*C/4)*T) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hN hK) hExp (by positivity)
        (mul_nonneg hK (by linarith))
    _ = _ := by ring

#print axioms pratt_actual_dyadic_roots_mass
end
end Pratt
