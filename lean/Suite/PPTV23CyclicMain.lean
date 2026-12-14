import Suite.PPTV23StrictReset
import Suite.PPTV23CyclicChannelProof
import Suite.PPTV22SingleRational

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators Matrix.L2OpNorm ComplexOrder Topology
noncomputable section
local notation "J" => PPTChoi.choi
local notation "Mat" => fun A : Type => Matrix A A ℂ

structure CyclicMarkovWitness (m : ℕ) (epsilon : ℝ) where
  K : Type
  [f : Fintype K]
  [d : DecidableEq K]
  [nh : Nonempty K]
  T : ℝ→(Mat K→ₗ[ℂ]Mat K)
  zero : T 0=LinearMap.id
  temporally_comp : ∀ s t, T (s+t)=(T s).comp (T t)
  channel : ∀ t≥0, T t 1=1 ∧ (∀ X,(T t X).trace=X.trace) ∧ (J (T t)).PosSemidef
  continuous : Continuous (fun t => J (T t))
  primitive : Tendsto (fun t => J (T t)) atTop (𝓝 (J (depolarizeMap : Mat K→ₗ[ℂ]Mat K)))
  positive_time_strict : ∀ t>0, (J (T t)).PosDef
  ppt_at_one : (ptWord (J (T 1))).PosDef
  nonEB_at_m : ¬productSeparable (J (T (m:ℝ)))
  gamma : ℝ
  gpos : 0<gamma
  close : ∀ t≥0, ProjectiveDiamondLE (T t-depolarizeMap) (2*Real.exp (-(gamma*t)))
  eta0 : 2*Real.exp (-gamma)<epsilon

attribute [instance] CyclicMarkovWitness.f CyclicMarkovWitness.d CyclicMarkovWitness.nh

theorem finite_cyclic_Markov_clock (m : ℕ) (hm : 2≤m) (epsilon : ℝ) (e0 : 0<epsilon) :
    Nonempty (CyclicMarkovWitness m epsilon) := by
  let n := m-1
  have em : m=n+1 := by dsimp [n]; omega
  obtain ⟨B,fB,dB,G,hu,ht,hp,hw,hl,hr,hn,he⟩ := arbitrarily_large_exact_rational_PPT_index n
  letI := fB
  letI := dB
  let gamma := 1+max 0 (Real.log (2/epsilon))
  have gp : 0<gamma := by dsimp [gamma]; have h := le_max_left (0:ℝ) (Real.log (2/epsilon)); linarith
  have eg : 2*Real.exp (-gamma)<epsilon := by
    have h : Real.log (2/epsilon)<gamma := by dsimp [gamma]; have q := le_max_right (0:ℝ) (Real.log (2/epsilon)); linarith
    have er : 2/epsilon<Real.exp gamma := by
      rw [← Real.exp_log (by positivity : 0<2/epsilon)]
      exact Real.exp_lt_exp.mpr h
    rw [Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
    have X := (div_lt_iff₀ e0).mp er
    nlinarith
  let t := Real.exp (-gamma)
  have t0 : 0<t := Real.exp_pos _
  have t1 : t<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos gp)
  obtain ⟨r,rp,no⟩ := normalized_buffer_survives G n hu ht hn t t0 t1
  let A := Σ i,padTypes B r i
  let P : Mat A→ₗ[ℂ]Mat A := assembledBlockLinearMap (padTypes B r) (padMaps G r)
  letI : Nonempty A := ⟨⟨true,⟨0,rp⟩⟩⟩
  obtain ⟨pu,pt⟩ := padMaps_unital_tp G r rp hu ht
  have pc := padded_choi_rational_ppt G ⟨hp,hw,hl,hr⟩ r
  have buffer : ¬productSeparable (Real.exp (-(gamma*m))•J (mapPower0 P m)+
      (1-Real.exp (-(gamma*m)))•J (depolarizeMap : Mat A→ₗ[ℂ]Mat A)) := by
    change ¬productSeparable (J (iterPositive ((t:ℂ)•P+(1-(t:ℂ))•depolarizeMap) n)) at no
    rw [depolarize_mix_powers _ _ pt pu,choi_add_linear,choi_smul_linear,choi_smul_linear] at no
    have expPow : (t:ℂ)^(n+1)=((Real.exp (-(gamma*m)):ℝ):ℂ) := by
      rw [← Complex.ofReal_pow]
      congr 1
      dsimp [t]
      rw [← Real.exp_nat_mul,← em]
      congr 1
      ring
    rw [expPow] at no
    rw [em,mapPower0_succ,← em]
    change ¬productSeparable (((Real.exp (-(gamma*m)):ℝ):ℂ)•J (iterPositive P n)+
      ((1-Real.exp (-(gamma*m)):ℝ):ℂ)•J (depolarizeMap : Mat A→ₗ[ℂ]Mat A))
    simpa only [Complex.ofReal_sub,Complex.ofReal_one] using no
  have eP := actual_cyclic_one_eventually_PPT P m (by omega) gamma gp pc.1 pc.2.1 pc.2.2.1 pu pt
  have eN := actual_cyclic_time_readout_eventually_nonsep P m (by omega) gamma pc.1 pt buffer
  have eK : ∀ᶠ k : ℕ in atTop, 0<k := by filter_upwards [eventually_ge_atTop 1] with k h; omega
  obtain ⟨k,hkK,hkP,hkN⟩ := (eK.and (eP.and eN)).exists
  let K := Σ _ : Fin k,A
  letI : Nonempty K := ⟨⟨⟨0,hkK⟩,⟨true,⟨0,rp⟩⟩⟩⟩
  let Xi := clockXi P k hkK
  let l := sourceClockRate k m
  have l0 : 0≤l := by dsimp [l,sourceClockRate]; positivity
  let T := resetMap Xi depolarizeMap l gamma
  obtain ⟨xu,xt⟩ := actual_clock_bistochastic P k hkK 1 pu pt
  have xc := clockXi_CP P pc.1 k hkK
  exact ⟨⟨K,T,actual_reset_identity Xi l gamma,
    fun s t => actual_reset_semigroup Xi l gamma s t xu xt,
    fun t th => actual_reset_bistochastic_CP Xi l gamma t l0 gp.le th xc xu xt,
    reset_choi_continuous Xi depolarizeMap l gamma,
    reset_choi_primitive Xi l gamma l0 gp xc xu xt,
    fun t h => actual_reset_strict_CP_positive_time Xi l gamma t l0 gp h xc,
    hkP hkK,hkN hkK,gamma,gp,
    fun t th => actual_reset_near_depolarization Xi l gamma t l0 th xc xu xt,eg⟩⟩

#print axioms finite_cyclic_Markov_clock
end
end LeanSuite.PPTSlot
