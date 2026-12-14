import Suite.PrattResumePressureCriticalLiteralWindow
import Suite.PrattResumePressureCriticalDyads
import Mathlib.Data.Complex.ExponentialBounds

namespace Pratt
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- The manuscript's literal floor window and actual dyads satisfy
the source U window, with fixed strict margins. The bound on j uses
log log Q ≤ (1+δ) log h, so it needs no assumed asymptotic uniformity. -/
theorem pratt_critical_actual_window_parameters
    (τ J b b' δ η e : ℝ)
    (hτ : 0<τ) (hτ1 : τ<1) (hJ : 0<J) (hb : 0<b) (hb' : 0<b')
    (hδ : 0<δ) (hη : 0<η) (hη1 : η<1) (he : 0<e) (heJ : e<J)
    (hLow : b'<b*(1-τ))
    (hAdm : J*(1+δ)<(1-η)*b')
    (hBudget : δ<(τ/J)*Real.log (3/2:ℝ))
    (hHeight : ∀ᶠ r : ℕ in atTop, r.Prime → b*(height r:ℝ)≤Real.log (r:ℝ))
    (Q₀ : ℕ) :
    ∀ᶠ h : ℕ in atTop,
      let A := 1+δ
      let k := prattCriticalWindowStart τ h
      let j := prattCriticalWindowStep J h
      let N := prattCriticalWindowBlocks τ J h
      let X := prattCriticalSeedCutoff A h
      let D := prattCriticalSeedDyads X (b'*(h:ℝ))
      0<k ∧ 1≤j ∧ 0<N ∧ k+N*j≤h ∧ Real.log 2≤(h:ℝ)^A ∧
      k≤h ∧
      A*Real.log (h:ℝ)-Real.log (b*(k:ℝ))≤(N:ℝ)*Real.log (3/2:ℝ) ∧
      (∀ r : ℕ, r.Prime → k≤height r → b*(height r:ℝ)≤Real.log (r:ℝ)) ∧
      (∀ s : ℕ, s.Prime → s≤X → b*(k:ℝ)≤Real.log (s:ℝ) →
        ∃ Q∈D,Q<s ∧ s≤2*Q) ∧
      (∀ Q∈D,Q₀≤Q ∧ 2≤Q ∧ b'*(h:ℝ)≤Real.log (Q:ℝ) ∧
        Real.log (Q:ℝ)≤(h:ℝ)^A ∧
        (j:ℝ)≤(1-η)*Real.log (Q:ℝ)/Real.log (Real.log (Q:ℝ))) ∧
      ((D.card:ℝ)≤1+(h:ℝ)^A/Real.log 2) ∧
      (J-e)*(h:ℝ)/Real.log (h:ℝ)≤(j:ℝ) := by
  obtain ⟨R,HR⟩ := eventually_atTop.mp hHeight
  obtain ⟨K,Jt,Nt⟩ := pratt_critical_literal_window_limits τ J hτ.le hτ1.le hJ
  let B := (b'+b*(1-τ))/2
  let G := (δ+(τ/J)*Real.log (3/2:ℝ))/2
  have Btop : B<b*(1-τ) := by dsimp [B]; linarith
  have Bbot : b'<B := by dsimp [B]; linarith
  have Bpos : 0<B := hb'.trans Bbot
  have Gtop : G<(τ/J)*Real.log (3/2:ℝ) := by dsimp [G]; linarith
  have Gbot : δ<G := by dsimp [G]; linarith
  have Apos : 0<1+δ := by linarith
  have hLog : Tendsto (fun h : ℕ=>Real.log (h:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hAL : J<(1-η)*b'/(1+δ) := (lt_div_iff₀ Apos).mpr hAdm
  have HJ : J-e<J := by linarith
  have htB := (K.const_mul b).eventually (lt_mem_nhds Btop)
  have htN := (Nt.mul_const (Real.log (3/2:ℝ))).eventually (lt_mem_nhds Gtop)
  have big (t c : ℝ) (hc : 0<c) : ∀ᶠ h : ℕ in atTop,t≤c*(h:ℝ) :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (t/c)).mono (fun h H=>
      (div_le_iff₀ hc).mp H |>.trans_eq (mul_comm _ _))
  filter_upwards [eventually_ge_atTop (2:ℕ),htB,htN,Jt.eventually (gt_mem_nhds hAL),
    Jt.eventually (lt_mem_nhds HJ),
    big (Real.log 2) (B-b') (sub_pos.mpr Bbot),
    big (Real.log ((max Q₀ 4:ℕ):ℝ)) b' hb',
    big (b*((Nat.log 2 R+1:ℕ):ℝ)) B Bpos,
    hLog.eventually_ge_atTop ((-Real.log b')/(G-δ))] with
      h hh hkB hNG hjH hjL hgap hQbig hKbig hGB
  dsimp only
  let A := 1+δ
  let k := prattCriticalWindowStart τ h
  let j := prattCriticalWindowStep J h
  let N := prattCriticalWindowBlocks τ J h
  let X := prattCriticalSeedCutoff A h
  let D := prattCriticalSeedDyads X (b'*(h:ℝ))
  let L := Real.log (h:ℝ)
  have hp : 0<(h:ℝ) := by exact_mod_cast (by omega : 0<h)
  have hHp : 1≤(h:ℝ) := by exact_mod_cast (by omega : 1≤h)
  have Lp : 0<L := Real.log_pos (by exact_mod_cast (by omega : 1<h))
  change B<b*((k:ℝ)/(h:ℝ)) at hkB
  have KB : B*(h:ℝ)<b*(k:ℝ) := by
    rw [←mul_div_assoc] at hkB
    exact (lt_div_iff₀ hp).mp hkB
  have kR : (Nat.log 2 R+1)≤k := by
    exact_mod_cast (le_of_lt ((mul_lt_mul_left hb).mp (hKbig.trans_lt KB)))
  have kpos : 0<k := by omega
  change G<(N:ℝ)/L*Real.log (3/2:ℝ) at hNG
  have NB : G*L<(N:ℝ)*Real.log (3/2:ℝ) := by
    rw [div_mul_eq_mul_div] at hNG
    exact (lt_div_iff₀ Lp).mp hNG
  have npos : 0<N := by
    by_contra! E
    have E' : N=0 := by omega
    rw [E',Nat.cast_zero,zero_mul] at NB
    exact (not_lt_of_ge (mul_nonneg (hδ.le.trans Gbot.le) Lp.le)) NB
  change J-e<(j:ℝ)*(L/(h:ℝ)) at hjL
  have JP : (J-e)*(h:ℝ)<(j:ℝ)*L := by
    rw [←mul_div_assoc] at hjL
    exact (lt_div_iff₀ hp).mp hjL
  have jpos : 1≤j := by
    by_contra! F
    have E : j=0 := by omega
    rw [E,Nat.cast_zero,zero_mul] at JP
    exact (not_lt_of_ge (mul_nonneg (by linarith : 0≤J-e) hp.le)) JP
  have Jlow : (J-e)*(h:ℝ)/L≤j := (div_le_iff₀ Lp).mpr JP.le
  have fit := pratt_critical_literal_window_fit τ hτ.le hτ1.le J h
  have kh : k≤h := by omega
  have hV : Real.log 2≤(h:ℝ)^A := by
    have E : 1≤(h:ℝ)^A := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hHp Apos.le
    exact (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)] : Real.log 2≤1).trans E
  have hX : 0<X := by
    have F : (1:ℝ)≤Real.exp ((h:ℝ)^A) :=
      Real.one_le_exp (Real.rpow_nonneg hp.le _)
    have H : 1≤X := Nat.le_floor (by simpa using F)
    omega
  have xlog : Real.log (X:ℝ)≤(h:ℝ)^A := by
    have E := Real.log_le_log (show 0<(X:ℝ) by exact_mod_cast hX)
      (Nat.floor_le (Real.exp_pos ((h:ℝ)^A)).le)
    simpa only [Real.log_exp] using E
  have kLow : b'*(h:ℝ)+Real.log 2≤b*(k:ℝ) := by linarith only [hgap,KB]
  have budget' : A*L-Real.log (b*(k:ℝ))≤(N:ℝ)*Real.log (3/2:ℝ) := by
    have Kb := Real.log_le_log (mul_pos hb' hp) ((mul_le_mul_of_nonneg_right Bbot.le hp.le).trans KB.le)
    rw [Real.log_mul hb'.ne' hp.ne'] at Kb
    have E := (div_le_iff₀ (sub_pos.mpr Gbot)).mp hGB
    dsimp [A,L] at *
    linarith only [Kb,E,NB]
  refine ⟨kpos,jpos,npos,fit,hV,kh,budget',?_,?_,?_,?_,Jlow⟩
  · intro r hr hkr
    apply HR r _ hr
    by_contra! hSmall
    have E := (height_le_log r hr).trans (Nat.log_mono_right hSmall.le : Nat.log 2 r≤Nat.log 2 R)
    omega
  · intro s hs hsX hslog
    exact pratt_critical_seed_dyads_cover X s _ hs.two_le hsX (kLow.trans hslog)
  · intro Q hQ
    obtain ⟨Qp,lo,hi⟩ := pratt_critical_seed_dyads_log_window X (b'*(h:ℝ)) hQ hX
    have Q4 : max Q₀ 4≤Q := by
      exact_mod_cast (Real.log_le_log_iff (by positivity : (0:ℝ)<(max Q₀ 4:ℕ))
        (by exact_mod_cast Qp)).mp (hQbig.trans lo)
    have uP : 0<Real.log (Q:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<Q))
    have loguP : 0<Real.log (Real.log (Q:ℝ)) := by
      apply Real.log_pos
      have E := Real.log_lt_log (Real.exp_pos 1)
        (show Real.exp 1<(Q:ℝ) from lt_of_lt_of_le Real.exp_one_lt_d9
          ((by norm_num : (2.7182818286:ℝ)≤4).trans
            (by exact_mod_cast (by omega : 4≤Q))))
      simpa only [Real.log_exp] using E
    have HlogU := Real.log_le_log uP (hi.trans xlog)
    rw [Real.log_rpow hp] at HlogU
    change (j:ℝ)*(L/(h:ℝ))<(1-η)*b'/A at hjH
    have JT : (j:ℝ)*L*A<(1-η)*b'*(h:ℝ) := by
      rw [←mul_div_assoc] at hjH
      exact (div_lt_div_iff₀ hp Apos).mp hjH
    refine ⟨(le_max_left _ _).trans Q4,by omega,lo,hi.trans xlog,
      (le_div_iff₀ loguP).mpr ?_⟩
    have E := mul_le_mul_of_nonneg_left HlogU (show 0≤(j:ℝ) by positivity)
    have T := mul_le_mul_of_nonneg_left lo (show 0≤1-η by linarith)
    nlinarith only [E,JT,T]
  · exact (pratt_critical_seed_dyads_card X _ hX).trans
      (add_le_add_left (div_le_div_of_nonneg_right xlog (Real.log_nonneg (by norm_num))) _)

#print axioms pratt_critical_actual_window_parameters
end
end Pratt


