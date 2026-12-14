import Suite.PrattResumeIteratesSeedPExceptional
import Suite.PrattResumeIteratesSeedSieveScale

namespace Pratt
open Filter Classical
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 6500000

def prattSeedPModuliBand (b : ℝ) (P : ℕ) : Finset ℕ :=
  ((Finset.Icc 2 (2*P)).filter Nat.Prime).filter (fun q : ℕ=>(P:ℝ)^b≤(q:ℝ))

/-- A single genuine P exception set for all high path labels up
to 2P, uniform across all test endpoints and all levels. Its
reciprocal mass is O(V^(1−D)) by literal dyadic P, not an assumed
exception mass interface. -/
theorem pratt_seed_literal_P_global_high_band (hP : PrattProgressionP) (b η R D : ℝ)
    (hb : 0<b) (hη : 0<η) (hη1 : η<1) (hR : 1+η<R) (hD : 0<D) :
    ∃ C K : ℝ,0≤C ∧ 0≤K ∧∀ᶠ P : ℕ in atTop,
      ∃ E : Finset ℕ, E⊆prattSeedPModuliBand b P ∧
      (∑ q∈E,1/(q:ℝ))≤K*(Real.log (P:ℝ))^(1-D) ∧
      ∀ q∈prattSeedPModuliBand b P, q∉E → ∀ y : ℕ,
        (q:ℝ)^(1+η)≤y → (y:ℝ)≤(q:ℝ)^R →
        |(prattProgressionPrimeCount y q:ℝ)-(y:ℝ)/((q:ℝ)*Real.log (y:ℝ))| ≤
          C*(Real.log (q:ℝ))^(-(1/20:ℝ))*((y:ℝ)/((q:ℝ)*Real.log (y:ℝ))) := by
  obtain ⟨C,hC,Q₀,hQ₀⟩ := hP η R D hη hη1 hR hD
  let L := Real.log 2
  have hL : 0<L := Real.log_pos (by norm_num)
  let K := (C/(b*L/6)^D)*(3/L)^(1-D)
  have hK : 0≤K := by dsimp [K]; positivity
  refine ⟨C,K,hC,hK,?_⟩
  have hNat : Tendsto (fun P : ℕ=>(P:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hNat
  filter_upwards [eventually_ge_atTop (2:ℕ),hLog.eventually_ge_atTop (4*L/b),
    hLog.eventually_ge_atTop ((2*Real.log ((Q₀+1:ℕ):ℝ))/b),
    hLog.eventually_ge_atTop L] with P hP2 hA hB hL1
  let V := Real.log (P:ℝ)
  let X := (P:ℝ)^b
  let Y := 2*(P:ℝ)
  let U := prattSeedPModuliBand b P
  have hP0 : (0:ℝ)<P := by exact_mod_cast (show 0<P by omega)
  have hV : 0<V := Real.log_pos (by exact_mod_cast (show 1<P by omega))
  change 4*L/b≤V at hA
  change 2*Real.log ((Q₀+1:ℕ):ℝ)/b≤V at hB
  change L≤V at hL1
  have h4 : 4*L≤b*V := by simpa only [mul_comm] using (div_le_iff₀ hb).mp hA
  have hX : (4:ℝ)≤X := by
    have hLog4 : Real.log 4=2*L := by
      rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
      dsimp [L]; ring
    dsimp [X]
    rw [Real.rpow_def_of_pos hP0,←Real.exp_log (show (0:ℝ)<4 by norm_num)]
    exact Real.exp_le_exp.mpr (by rw [hLog4]; nlinarith only [h4,hL.le])
  have hU (q : ℕ) (hq : q∈U) : X≤(q:ℝ) ∧ q.Prime ∧ (q:ℝ)≤Y := by
    have hu := Finset.mem_filter.mp (show q∈prattSeedPModuliBand b P from hq)
    have hv := Finset.mem_filter.mp hu.1
    have hqI := hv.1
    have hqP := hv.2
    have hqX := hu.2
    exact ⟨hqX,hqP,by dsimp [Y]; exact_mod_cast (Finset.mem_Icc.mp hqI).2⟩
  by_cases hXY : X≤Y
  · obtain ⟨a,z,ha,haz,hlo,hup,hY,haL,hzL⟩ := pratt_seed_sieve_real_scale_cover X Y hX hXY
    let I := Finset.Icc a z
    have hLa : b*V/2≤(a:ℝ)*L := by
      change Real.log X-2*L≤(a:ℝ)*L at haL
      dsimp [X] at haL
      rw [Real.log_rpow hP0] at haL
      linarith only [haL,h4]
    have hQ : Q₀≤2^a := by
      have H := (div_le_iff₀ hb).mp hB
      have hEq : ((2^a:ℕ):ℝ)=Real.exp ((a:ℝ)*L) := by
        push_cast
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      apply (Nat.le_succ Q₀).trans
      exact_mod_cast (show ((Q₀+1:ℕ):ℝ)≤((2^a:ℕ):ℝ) by
        rw [hEq,←Real.exp_log (by positivity : 0<((Q₀+1:ℕ):ℝ))]
        exact Real.exp_le_exp.mpr (by nlinarith only [H,hLa]))
    have hState (i : ℕ) (hi : i∈I) : Q₀≤2^i :=
      hQ.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Finset.mem_Icc.mp hi).1)
    have hSelect (i : ℕ) :
        ∃ Ei : Finset ℕ, i∈I →
        Ei⊆((Finset.Icc (2^i+1) (2*(2^i))).filter Nat.Prime) ∧
        (Ei.card:ℝ)≤C*((2^i:ℕ):ℝ)/(Real.log ((2^i:ℕ):ℝ))^D ∧
        ∀ q, q.Prime → 2^i<q → q≤2*(2^i) → q∉Ei → ∀ y : ℕ,
          (q:ℝ)^(1+η)≤y → (y:ℝ)≤(q:ℝ)^R →
          |(prattProgressionPrimeCount y q:ℝ)-(y:ℝ)/((q:ℝ)*Real.log (y:ℝ))| ≤
            C*(Real.log (q:ℝ))^(-(1/20:ℝ))*((y:ℝ)/((q:ℝ)*Real.log (y:ℝ))) := by
      by_cases hi : i∈I
      · obtain ⟨E,hE,hCard,hGood⟩ := hQ₀ (2^i) (hState i hi)
        exact ⟨E,fun _=>⟨hE,hCard,hGood⟩⟩
      · exact ⟨∅,fun hh=>(hi hh).elim⟩
    choose E hE using hSelect
    let F := U∩I.biUnion E
    refine ⟨F,Finset.inter_subset_left,?_,?_⟩
    · have hLogY : Real.log Y=L+V := by dsimp [Y,L,V]; rw [Real.log_mul (by norm_num) hP0.ne']
      have hIcard : (I.card:ℝ)≤3*V/L := by
        dsimp only [I]
        rw [Nat.card_Icc]
        have hh : z+1-a=z-a+1 := by omega
        rw [hh]
        apply (le_div_iff₀ hL).mpr
        have H := (le_div_iff₀ hL).mp (show ((z-a+1:ℕ):ℝ)-1≤Real.log Y/L by linarith only [hzL])
        rw [hLogY] at H
        nlinarith only [H,hL1]
      have hV' : 0<3*V/L := by positivity
      have hLb : 0<b*L/6 := by positivity
      have hEr := pratt_seed_P_exception_reciprocal I E C D (b*V/2) (3*V/L) (b*L/6)
        hC hD.le hV' hLb hIcard (by rw [show b*L/6*(3*V/L)=b*V/2 by field_simp [hL.ne'] <;> ring]) (by
          intro i hi
          have H : (a:ℝ)≤(i:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
          push_cast
          rw [Real.log_pow]
          exact hLa.trans (mul_le_mul_of_nonneg_right H hL.le)) (by
          intro i hi q hq
          exact Nat.lt_of_succ_le (Finset.mem_Icc.mp (Finset.mem_filter.mp ((hE i hi).1 hq)).1).1)
        (fun i hi=>(hE i hi).2.1)
      apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right : F⊆I.biUnion E)
        (fun _ _ _=>by positivity)).trans
      apply hEr.trans_eq
      have he : 3*V/L=(3/L)*V := by ring
      rw [he,Real.mul_rpow (by positivity) hV.le]
      dsimp [K,V]
      ring
    · intro q hq hqE y hyL hyU
      obtain ⟨hXq,hqP,hYq⟩ := hU q hq
      have hqlo : 2^a<q := by exact_mod_cast (hlo.trans_le hXq)
      have hqhi : q ≤ 2^(z+1) := by exact_mod_cast (hYq.trans hup)
      let i := (q-1).log2
      have h1 : 2^i≤q-1 := Nat.log2_self_le (by have := hqP.two_le; omega)
      have h2 : q-1<2^(i+1) := Nat.lt_log2_self
      have hia : a ≤ i := by
        by_contra! hh
        have H := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show i+1≤a by omega)
        omega
      have hiz : i ≤ z := by
        by_contra! hh
        have H := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show z + 1 ≤ i by omega)
        omega
      have hi : i∈I := Finset.mem_Icc.mpr ⟨hia,hiz⟩
      have hNot : q∉E i := fun hh=> hqE
        (Finset.mem_inter.mpr ⟨hq,Finset.mem_biUnion.mpr ⟨i,hi,hh⟩⟩)
      have H₂ : q ≤ 2*(2^i) := by rw [pow_succ] at h2; rw [mul_comm 2]; omega
      exact (hE i hi).2.2 q hqP (by omega) H₂
        hNot y hyL hyU
  · refine ⟨∅,Finset.empty_subset _,by simpa only [Finset.sum_empty] using (mul_nonneg hK (Real.rpow_nonneg hV.le (1-D))),?_⟩
    intro q hq
    obtain ⟨hXq,_,hYq⟩ := hU q hq
    exact (hXY (hXq.trans hYq)).elim

#print axioms pratt_seed_literal_P_global_high_band
end
end Pratt

