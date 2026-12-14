import Suite.PrattResumeLabelActualGoodSparseCost
import Suite.PrattResumeLabelRenewalMass

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3100000

def prattLabelLargeExc (C Z u : ℝ) : Finset ℕ :=
  (prattLabelExpPrimeCut u).filter (fun q : ℕ=>Real.exp Z<(q:ℝ) ∧ prattLabelHeightBad C q)

theorem pratt_label_log_index_lower (p : ℕ) (hp : 1<p) :
    Real.log (p:ℝ)≤(prattLabelDyadIndex p:ℝ)+1 := by
  let j := prattLabelDyadIndex p
  have h := (pratt_label_actual_dyad_index p hp).2
  have HP : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have HR : (p:ℝ)≤2*(2:ℝ)^j := by
    change p≤2*2^j at h
    exact_mod_cast h
  have H := Real.log_le_log HP HR
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at H
  have hLog := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have J : 0≤(j:ℝ) := Nat.cast_nonneg _
  nlinarith only [H,hLog,mul_nonneg J (show 0≤1-Real.log 2 by linarith)]

theorem pratt_label_large_sparse_window_global (B : ℝ) (hB : 1<B) :
    ∃ C K Z₀ : ℝ,1≤C ∧ 0<K ∧ Real.exp 1≤Z₀ ∧
      ∀ Z u : ℝ,Z₀≤Z → Z≤u → u≤Z^B →
        (∑ q∈prattLabelLargeExc C Z u,prattLabelPrimeLogWeight q)≤K/Z^5 ∧
        (∀ f : ℕ→ℝ,(∀ q : ℕ,(q:ℝ)≤Real.exp Z → f q=0) →
          (∀ q,q.Prime→|f q|≤1) →
          ∀ p∈prattLabelExpPrimeCut u,p∉prattLabelLargeExc C Z u →
            |labelCost f p|≤K*(Real.log Z/Z)*Real.log (p:ℝ)) := by
  obtain ⟨C,K,hC,hK,J₀,hJ₀,HT⟩:=pratt_label_large_height_exception_log_tail
  let l := Real.log 2
  let Z₀ := Real.exp 1+ (16*C*B^2)^2+4*(J₀:ℝ)+4+Real.exp 1/l
  have hL : 0<l := Real.log_pos (by norm_num)
  have hJ₀R : (0:ℝ)≤J₀ := Nat.cast_nonneg J₀
  have hZ₀ : Real.exp 1≤Z₀ := by unfold Z₀; linarith only [sq_nonneg (16*C*B^2),hJ₀R,div_nonneg (Real.exp_pos 1).le hL.le]
  let M := K*4^5+(C*B+1)
  have hM : 0<M := by unfold M; positivity
  refine ⟨C,M,Z₀,hC,hM,hZ₀,?_⟩
  intro Z u hZZ hu hU
  have hZ : 0<Z := ((Real.exp_pos _).trans_le hZ₀).trans_le hZZ
  have hZ₁ : Real.exp 1≤Z := hZ₀.trans hZZ
  have hLogZ : 1≤Real.log Z := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hZ₁
  have hh₀ : (16*C*B^2)^2≤Z := by
    have H : (16*C*B^2)^2≤Z₀ := by
      unfold Z₀
      linarith only [Real.exp_pos 1,hJ₀R,div_nonneg (Real.exp_pos 1).le hL.le]
    exact H.trans hZZ
  have hZJ : 4*(J₀:ℝ)+4+Real.exp 1/l≤Z := by unfold Z₀ at hZZ; linarith only [hZZ,Real.exp_pos 1,sq_nonneg (16*C*B^2)]
  have hZ₄ : 4≤Z := by linarith only [hZJ,hJ₀R,div_nonneg (Real.exp_pos 1).le hL.le]
  let J := ⌊Z/2⌋₊
  have hEL : 0≤Real.exp 1/l := div_nonneg (Real.exp_pos 1).le hL.le
  have hJ : J₀≤J := Nat.le_floor (by linarith only [hZJ,hJ₀R,hEL])
  have hJlower : Z/4≤(J:ℝ) := by
    have H := Nat.lt_floor_add_one (Z/2)
    change Z/2<(J:ℝ)+1 at H
    linarith only [H,hZ₄]
  let E := prattLabelLargeExc C Z u
  have hIdx (p : ℕ) (hp : p.Prime) (hE : Real.exp Z<(p:ℝ)) :
      J≤prattLabelDyadIndex p ∧
      1≤Real.log (Real.log ((2^prattLabelDyadIndex p : ℕ):ℝ)) := by
    have HH := Real.log_lt_log (Real.exp_pos _) hE
    rw [Real.log_exp] at HH
    let j := prattLabelDyadIndex p
    have HJ : Z<(j:ℝ)+1 := HH.trans_le (pratt_label_log_index_lower p hp.one_lt)
    have hJle : J≤j := by
      have H : (J:ℝ)≤Z/2 := Nat.floor_le (by positivity)
      exact_mod_cast (show (J:ℝ)≤j by linarith only [H,HJ,hZ₄])
    have H₁ : Real.exp 1/l≤(j:ℝ) := by
      linarith only [HJ,hZJ,hJ₀R]
    have H₂ : Real.exp 1≤Real.log ((2^j:ℕ):ℝ) := by
      rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
      exact (div_le_iff₀ hL).mp H₁
    exact ⟨hJle,by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) H₂⟩
  constructor
  · have HS (p : ℕ) (hp : p∈E) : J≤prattLabelDyadIndex p ∧ prattLabelHeightBad C p := by
      obtain ⟨hp₁,hp₂,hp₃⟩:=Finset.mem_filter.mp hp
      exact ⟨(hIdx p (Finset.mem_filter.mp hp₁).2 hp₂).1,hp₃⟩
    have HX := HT J hJ E HS
    refine HX.trans ?_
    have HZp : 0<Z/4 := by positivity
    have HH : (Z/4)^5≤(J:ℝ)^5 := pow_le_pow_left₀ HZp.le hJlower _
    refine (div_le_div_of_nonneg_left hK.le (by positivity) HH).trans ?_
    rw [show K/(Z/4)^5=(K*4^5)/Z^5 by field_simp [hZ.ne'] <;> ring]
    have HM' : K*4^5≤M := by
      unfold M
      have H : 0≤C*B := mul_nonneg (by linarith) (by linarith)
      linarith
    exact div_le_div_of_nonneg_right HM' (by positivity)
  · intro f hf hg p hp hBad
    obtain ⟨hpI,hpP⟩:=Finset.mem_filter.mp hp
    have hpR : (p:ℝ)≤Real.exp u :=
      (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hpI).2
    have hLP : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_lt.le)
    have hNZ : 0≤Real.log Z/Z := div_nonneg (by linarith) hZ.le
    by_cases h : (p:ℝ)≤Real.exp Z
    · have hV : labelCost f p=0 := by
        apply prattLabelCost_zero_below f (p+1) p (by omega)
        intro q hq
        apply hf
        exact (show (q:ℝ)≤p by exact_mod_cast (show q≤p by omega)).trans h
      rw [hV,abs_zero]
      exact mul_nonneg (mul_nonneg hM.le hNZ) hLP
    · have hPe : ¬prattLabelHeightBad C p := fun H=>
        hBad (Finset.mem_filter.mpr ⟨hp,lt_of_not_ge h,H⟩)
      have hT := (hIdx p hpP (lt_of_not_ge h)).2
      exact (pratt_label_actual_good_sparse_cost C B Z hC hB hZ₁ hh₀ p hpP
        (hpR.trans (Real.exp_le_exp.mpr hU)) hT hPe f hf hg).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show C*B+1≤M from le_add_of_nonneg_left (by positivity)) hNZ) hLP)

#print axioms pratt_label_large_sparse_window_global
end
end Pratt
