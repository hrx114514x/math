import Suite.PrattResumeIteratesComparableDyadicExhaustion

namespace Pratt
open Set Filter
open scoped Topology Classical
noncomputable section

theorem pratt_actual_full_prime_prefix_identify (N : ℕ) :
    prattActualFullPrefix true N=prattActualPrimePrefix N := by
  ext n
  simp only [prattActualFullPrefix, prattActualPrimePrefix, Finset.mem_filter,
    Finset.mem_Icc, Finset.mem_range, true_implies]
  exact ⟨fun h=>⟨by omega,h.2⟩,fun h=>⟨⟨h.2.pos,by omega⟩,h.2⟩⟩

theorem pratt_actual_full_integer_prefix_count (N : ℕ) :
    (prattActualFullPrefix false N).card=N := by
  simp [prattActualFullPrefix,Nat.card_Icc]

theorem pratt_actual_full_prime_prefix_elementary_lower :
    ∀ᶠ N : ℕ in atTop, (Real.log 4/18)*(N:ℝ)/Real.log (N:ℝ)≤
      ((prattActualFullPrefix true N).card:ℝ) := by
  have Half : Tendsto (fun N : ℕ=>N/2) atTop atTop := by
    simpa [prattPrefixCut] using (pratt_prefix_cut_tendsto 1)
  filter_upwards [Half.eventually pratt_prime_dyad_count_elementary,
    eventually_ge_atTop (4:ℕ)] with N est hN
  let M := N/2
  have N4 : (4:ℝ)≤N := by exact_mod_cast hN
  have L : (N:ℝ)≤3*(M:ℝ) := by
    have H : N≤3*M := by dsimp [M]; omega
    exact_mod_cast H
  have MN : 2*(M:ℝ)≤N := by exact_mod_cast (show 2*M≤N by dsimp [M]; omega)
  have M2 : (2:ℝ)≤M := by exact_mod_cast (show 2≤M by dsimp [M]; omega)
  have z : 0<Real.log (2*(M:ℝ)) := Real.log_pos (by linarith only [M2])
  have zN : 0<Real.log (N:ℝ) := Real.log_pos (by linarith only [N4])
  have logMN := Real.log_le_log (by linarith only [M2] : 0<2*(M:ℝ)) MN
  have c : 0<Real.log 4 := Real.log_pos (by norm_num)
  have H : (Real.log 4/18)*(N:ℝ)≤(Real.log 4/6)*(M:ℝ) := by
    have Q := mul_le_mul_of_nonneg_left L c.le
    nlinarith only [Q]
  have R : (Real.log 4/18)*(N:ℝ)/Real.log (N:ℝ)≤
      (Real.log 4/6)*(M:ℝ)/Real.log (2*(M:ℝ)) :=
    div_le_div_of_nonneg_right H zN.le |>.trans
      (div_le_div_of_nonneg_left (by positivity) z logMN)
  have DS : prattSparsePrimeDyad M⊆prattActualFullPrefix true N := by
    intro n hn
    obtain ⟨hI,hP⟩:=Finset.mem_filter.mp hn
    obtain ⟨nM,nN⟩:=Finset.mem_Ioc.mp hI
    have comp : 2*M≤N := by dsimp [M]; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,nN.trans comp⟩,fun _=>hP⟩
  exact R.trans (est.trans (by exact_mod_cast Finset.card_le_card DS))

/-- A sufficiently deep fixed cutoff discards a vanishing-in-depth
fraction of both literal prefix samples. The prime case uses only the
elementary binomial/primorial bounds, not PNT. -/
theorem pratt_actual_prefix_tail_uniform_depth (primeOnly : Bool) :
    ∃ C : ℝ, 0<C ∧ ∀ j : ℕ, ∀ᶠ N : ℕ in atTop,
      ((prattActualFullPrefix primeOnly (prattPrefixCut N j)).card:ℝ)≤
        (C/(2:ℝ)^j)*((prattActualFullPrefix primeOnly N).card:ℝ) := by
  cases primeOnly
  · refine ⟨1,by norm_num,fun j=>Eventually.of_forall (fun N=>?_ )⟩
    rw [pratt_actual_full_integer_prefix_count,pratt_actual_full_integer_prefix_count]
    rw [div_mul_eq_mul_div,one_mul]
    apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^j)).mpr
    have H : prattPrefixCut N j*2^j≤N := by rw [pratt_prefix_cut_pow]; exact Nat.div_mul_le_self _ _
    exact_mod_cast H
  · let c := Real.log 4/18
    let K := 2+2*Real.log 4
    have c0 : 0<c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
    have K0 : 0<K := by dsimp [K]; positivity
    refine ⟨2*K/c,by positivity,fun j=>?_⟩
    let d : ℕ := 2^j
    have d0 : 0<d := by dsimp [d]; positivity
    have L0 : 0≤Real.log (2*(d:ℝ)) :=
      Real.log_nonneg (by linarith [show (1:ℝ)≤d by exact_mod_cast d0])
    have TM := pratt_prefix_cut_tendsto j
    have XM := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp TM)
    filter_upwards [pratt_actual_full_prime_prefix_elementary_lower,
      TM.eventually_ge_atTop (2:ℕ), XM.eventually_ge_atTop (Real.log (2*(d:ℝ)))]
      with N hN hM hML
    let M := prattPrefixCut N j
    change 2≤M at hM
    change Real.log (2*(d:ℝ))≤Real.log (M:ℝ) at hML
    have Mc2 : (2:ℝ)≤M := by exact_mod_cast hM
    have Mc0 : 0<(M:ℝ) := by linarith
    have dR0 : 0<(d:ℝ) := by exact_mod_cast d0
    have N2 : 2≤N := hM.trans (pratt_prefix_cut_le N j)
    have lcM := Real.log_pos (show (1:ℝ)<M by linarith)
    have lcN := Real.log_pos (show (1:ℝ)<N by exact_mod_cast (show 1<N by omega))
    have divM : M=N/d := pratt_prefix_cut_pow N j
    have MdN : ((M:ℝ)*(d:ℝ))≤N := by
      exact_mod_cast (show M*d≤N by rw [divM]; exact Nat.div_mul_le_self _ _)
    have N2Md : (N:ℝ)≤2*(d:ℝ)*(M:ℝ) := by
      have P := Nat.mod_add_div N d
      have Q := Nat.mod_lt N d0
      rw [←divM] at P
      have A : N≤d*M+d := by omega
      have B : d*M+d≤2*d*M := by
        have X : d≤d*M := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left d (show 1≤M by omega)
        calc d*M+d≤d*M+d*M := Nat.add_le_add_left X _
             _=2*d*M := by ring
      exact_mod_cast A.trans B
    have logN : Real.log (N:ℝ)≤2*Real.log (M:ℝ) := by
      have Q := Real.log_le_log (by exact_mod_cast (show 0<N by omega)) N2Md
      rw [Real.log_mul (by positivity : (2*(d:ℝ))≠0) Mc0.ne'] at Q
      linarith only [Q,hML]
    have A := (pratt_actual_prime_prefix_chebyshev M hM)
    rw [←pratt_actual_full_prime_prefix_identify] at A
    have B : K*(M:ℝ)/Real.log (M:ℝ)≤
        (2*K/(d:ℝ))*(N:ℝ)/Real.log (N:ℝ) := by
      rw [div_le_div_iff₀ lcM lcN]
      have B1 := mul_le_mul_of_nonneg_left logN (mul_nonneg K0.le Mc0.le)
      apply B1.trans
      have M' := (le_div_iff₀ dR0).mpr MdN
      calc K*(M:ℝ)*(2*Real.log (M:ℝ))=2*K*(M:ℝ)*Real.log (M:ℝ) := by ring
           _≤2*K*((N:ℝ)/(d:ℝ))*Real.log (M:ℝ) :=
             mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left M' (by positivity)) lcM.le
           _=(2*K/(d:ℝ))*(N:ℝ)*Real.log (M:ℝ) := by ring
    have E : (2*K/(d:ℝ))*(N:ℝ)/Real.log (N:ℝ)=
        ((2*K/c)/(d:ℝ))*(c*(N:ℝ)/Real.log (N:ℝ)) := by
      field_simp [c0.ne']; ring
    have W := A.trans (B.trans_eq E)
    have Q := mul_le_mul_of_nonneg_left hN (by positivity : 0≤(2*K/c)/(d:ℝ))
    have Eq : (d:ℝ)=(2:ℝ)^j := by dsimp [d]; push_cast; rfl
    simpa only [Eq] using W.trans Q

#print axioms pratt_actual_full_prime_prefix_elementary_lower
#print axioms pratt_actual_prefix_tail_uniform_depth
end
end Pratt
