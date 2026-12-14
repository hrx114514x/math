import Suite.PPTV23SourceAllBlocksStrict
import Suite.PPTV23SourceLateThreshold
import Suite.PPTV23SourceLateNonEB
import Suite.PPTV23PrimitiveReversibleUpgrade
import Suite.PPTV22SingleRational
import Suite.PPTV23NoisyOrbitSeparable

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 2200000
local notation "Mat" => (fun A : Type => Matrix A A ℂ)
local notation "J" => PPTChoi.choi

structure ReversibleMarkovWitness (m : ℕ) where
  K : Type
  [f : Fintype K]
  [d : DecidableEq K]
  [nh : Nonempty K]
  generator : Mat K→ₗ[ℂ]Mat K
  selfAdjoint : HSSelfAdjoint generator
  zero : expGenerator generator 0=LinearMap.id
  temporally_comp : ∀ s t, expGenerator generator (s+t)=(expGenerator generator s).comp (expGenerator generator t)
  channel : ∀ t≥0, expGenerator generator t 1=1 ∧
    (∀ X,(expGenerator generator t X).trace=X.trace) ∧ (J (expGenerator generator t)).PosSemidef
  continuous : Continuous (fun t => J (expGenerator generator t))
  primitive : Tendsto (fun t => J (expGenerator generator t)) atTop
    (𝓝 (J (depolarizeMap : Mat K→ₗ[ℂ]Mat K)))
  finite_EB : ∀ᶠ t : ℝ in atTop, productSeparable (J (expGenerator generator t))
  ppt_at_one : (ptWord (J (expGenerator generator 1))).PosDef
  nonEB_at_m : ¬productSeparable (J (expGenerator generator (m:ℝ)))

attribute [instance] ReversibleMarkovWitness.f ReversibleMarkovWitness.d ReversibleMarkovWitness.nh

/-- Source path/leaf reversible branch. A small homogeneous depolarization
may be added to the literal finite reversible generator to guarantee primitive
convergence while preserving both endpoint assertions. -/
theorem finite_reversible_Markov_clock (m : ℕ) (hm : 2≤m) :
    Nonempty (ReversibleMarkovWitness m) := by
  let r := 2*m+1
  have r0 : 0<r := by dsimp [r]; omega
  have rr : 2*m<r := by simp [r]
  let a := r-1
  have ra : r=a+1 := by dsimp [a]; omega
  obtain ⟨A,fA,dA,F,fu,ft,fp,fw,fl,fr,hno,_⟩ := arbitrarily_large_exact_rational_PPT_index a
  letI := fA
  letI := dA
  letI : Nonempty A := by
    by_cases h : Nonempty A
    · exact h
    · letI : IsEmpty A := not_nonempty_iff.mp h
      exact False.elim (hno (by
        have e : J (iterPositive F a)=0 := by ext p; exact (IsEmpty.false p.1).elim
        rw [e]
        exact productSeparable_zero))
  let R := mapFromChoi (hsAdjointChoi (J F))
  have rev : hsAdjointChoi (J F)=J R := (choi_mapFromChoi _).symm
  obtain ⟨ru,rt,rp⟩ := adjoint_bistochastic_rational F fu ft ⟨fp,fw,fl,fr⟩
  have fpt : (ptWord (J F)).PosSemidef := fw.symm ▸ fp
  have rpt : (ptWord (J R)).PosSemidef := rp.2.1.symm ▸ rp.1
  have fn : ¬productSeparable (J (mapPower0 F r)) := by
    rwa [ra,mapPower0_succ_iter]
  obtain ⟨ε,ep,near⟩ := nonseparability_stable_entries _ fn
  let ν := Real.log ((Fintype.card A:ℝ)+1)+1
  have νp : Real.log ((Fintype.card A:ℝ)+1)<ν := by dsimp [ν]; linarith
  have ν0 : 0≤ν := (Real.log_nonneg (by linarith [show 0≤(Fintype.card A:ℝ) by positivity])).trans νp.le
  obtain ⟨H₀,blockPPT⟩ := source_all_blocks_timeOne_strict (A:=A) ν νp
  let η := ε/(Fintype.card A:ℝ)
  have ηp : 0<η := by dsimp [η]; positivity
  let ζ := Real.log (1+η/2)
  have ζp : 0<ζ := Real.log_pos (by linarith)
  obtain ⟨H₁,h₁⟩ := exists_nat_gt (ν+2)
  obtain ⟨H₂,h₂⟩ := exists_nat_gt (8*(m:ℝ)^2/ζ)
  let H := max (max H₀ 4) (max H₁ H₂)
  have hH : H₀≤H := le_trans (le_max_left _ _) (le_max_left _ _)
  have h4 : 4≤H := le_trans (le_max_right _ _) (le_max_left _ _)
  have hL : ν+2≤4*(H:ℝ) := by
    have e : H₁≤H := le_trans (le_max_left _ _) (le_max_right _ _)
    have c : (H₁:ℝ)≤(H:ℝ) := by exact_mod_cast e
    linarith [show 0≤(H:ℝ) by positivity]
  let K := 2*H
  have k0 : 0<K := by dsimp [K]; omega
  have kp : 0<(K:ℝ) := by exact_mod_cast k0
  have expHigh : Real.exp (8*(m:ℝ)^2/(K:ℝ)^5)<1+η/2 := by
    have e : H₂≤H := le_trans (le_max_right _ _) (le_max_right _ _)
    have Hh : 8*(m:ℝ)^2/ζ < H := h₂.trans_le (by exact_mod_cast e)
    have hk : (H:ℝ)≤(K:ℝ) := by dsimp [K]; push_cast; linarith
    have k1 : (1:ℝ)≤K := by exact_mod_cast k0
    have pow : (K:ℝ)≤(K:ℝ)^5 := by
      simpa using pow_le_pow_right₀ k1 (by decide : 1≤5)
    have mlt := (div_lt_iff₀ ζp).1 Hh
    have bound := (mul_le_mul_of_nonneg_right (hk.trans pow) ζp.le)
    have l : 8*(m:ℝ)^2/(K:ℝ)^5<ζ :=
      (div_lt_iff₀ (pow_pos kp _)).2 (by linarith)
    exact (Real.exp_lt_exp.mpr l).trans_eq (Real.exp_log (by positivity))
  obtain ⟨δ₀,d0,late⟩ := source_late_mass_threshold r m K (by omega) rr k0 η ηp expHigh
  let δ := min (δ₀/2) (min 1 (1/(2^(K+3)*(K.factorial:ℝ))))
  have dp : 0<δ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have db : δ≤1/(2^(K+3)*(K.factorial:ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
  have d1 : δ≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have dsmall : δ<δ₀ := (min_le_left _ _).trans_lt (by linarith)
  let leaves := K^6
  let n := r*K
  let μ : ℝ := 2/(K:ℝ)^5
  let c : ℝ := 2*(K:ℝ)+2*δ
  let q := sourceWalkRate (n:=n) (leaves:=leaves) δ μ ν
  let G := sourceWalkChannel (n:=n) (leaves:=leaves) K F R
  let V := Σ _ : sourceWalkVertex n leaves,A
  letI : Nonempty V := ⟨⟨.inl 0,Classical.choice ‹Nonempty A›⟩⟩
  have mu0 : 0<μ := by dsimp [μ]; positivity
  have mu2 : μ≤2 := by
    dsimp [μ]
    have h : (1:ℝ)≤K := by exact_mod_cast k0
    exact (div_le_iff₀ (by positivity)).2 (by have e := one_le_pow₀ h (n:=5); linarith)
  have leaf : 0<leaves := by dsimp [leaves]; positivity
  have c0 : 0<c := by dsimp [c]; positivity
  have cu : 2*δ+(leaves:ℝ)*μ≤c := by
    apply le_of_eq
    dsimp [c,leaves,μ]
    push_cast
    field_simp
    ring
  have cv : μ+ν≤c := by
    dsimp [c,K]
    push_cast
    linarith
  let props i j := sourceWalk_channel_properties (n:=n) (leaves:=leaves) K F R fu ru ft rt fp rp.1 i j
  have q0 := sourceWalkRate_nonneg (n:=n) (leaves:=leaves) δ μ ν dp.le mu0.le ν0
  have qs := sourceWalkRate_symmetric (n:=n) (leaves:=leaves) δ μ ν
  have gs := sourceWalk_hs_reverse (n:=n) (leaves:=leaves) K F R rev
  have U (i j : sourceWalkVertex n leaves) : G i j 1=1 := (props i j).1
  have P (i j : sourceWalkVertex n leaves) : (J (G i j)).PosSemidef := (props i j).2.2
  have block (i j : sourceWalkVertex n leaves) :
      (ptWord (J (reversibleReadout q G 0 1 i j))).PosDef :=
    blockPPT H hH h4 hL δ 0 dp db n F R fu ru ft rt ⟨fp,fpt⟩ ⟨rp.1,rpt⟩ rev i j
  have ne := reversible_finite_dephase_from_readout_blocks q G 1 q0 qs U gs P (by norm_num) block
  obtain ⟨d,dt,dlarge⟩ :=
    (ne.and (eventually_ge_atTop ((∑ i,(sourceExitRate q i)^2)/2))).exists
  have divide : n/K=r := by dsimp [n]; rw [Nat.mul_comm, Nat.mul_div_cancel_left _ k0]
  have late_mass := late δ ν dp d1 dsmall ν0 cv
  have no := source_late_nonEB_from_radius (n:=n) (leaves:=leaves) K k0 F R fu ru ft rt fp rp.1 ε ep
    (by rw [divide]; exact near) δ μ ν 0 c (m:ℝ) dp mu0 ν0 c0
    (by exact_mod_cast (show 0<m by omega)) leaf cu cv late_mass
  let L := reversibleJumpGenerator q G d
  obtain ⟨u0,t0⟩ := actual_reversible_generator_balance q G d qs U gs
  have cp (s : ℝ) (s0 : 0≤s) : (J (expGenerator L s)).PosSemidef :=
    (reversible_generator_induces_CPTP q G d s q0 qs U gs P s0 dlarge).2.2
  have self := source_reversible_generator_HS q G d qs gs
  have late_no := reversible_nonEB_of_readout q G d (m:ℝ) (.inl 0) (.inl (Fin.last n)) no
  obtain ⟨L',hs,ch,pt,no,prim⟩ := primitive_reversible_upgrade L self u0 t0 cp (m:ℝ)
    (by exact_mod_cast (show 0<m by omega)) dt late_no
  have finite : ∀ᶠ s : ℝ in atTop,productSeparable (J (expGenerator L' s)) := by
    apply choi_depolarize_limit_eventually_separable _ _ prim
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    exact (ch s hs).2.2.isHermitian
  exact ⟨{ K := V
           generator := L'
           selfAdjoint := hs
           zero := expGenerator_zero L'
           temporally_comp := expGenerator_comp L'
           channel := ch
           continuous := expGenerator_continuous L'
           primitive := prim
           finite_EB := finite
           ppt_at_one := pt
           nonEB_at_m := no }⟩

#print axioms finite_reversible_Markov_clock
end
end LeanSuite.PPTSlot
