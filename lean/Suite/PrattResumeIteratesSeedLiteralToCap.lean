import Suite.PrattResumeIteratesSeedCapWindow
import Suite.PrattResumeIteratesSeedDensityToProbability

namespace Pratt
open scoped Topology BigOperators
open Filter Classical
noncomputable section
set_option maxHeartbeats 6500000

/-- Literal dyadic induction output of the original two-spread
argument, with t=2N and T=loglog A. This is the remaining spreading
statement, not the final seed probability. -/
def PrattIteratesLiteralDyadicInduction
    (η δ γ lo hi D : ℝ) (admitDepthRatio : ℝ → Prop) : Prop :=
  ∃ c : ℝ,0<c ∧ ∀ᶠ A : ℕ in atTop,
    let T := prattIteratesSeedClock A
    let Y₀ := Real.exp (Real.exp (η*T))
    ∀ e∈prattIteratesSeedChoices (prattIteratesSeedModBound δ A) (prattIteratesSeedDepthBound D A)
        (fun k=>admitDepthRatio ((k:ℝ)/T)),
    ∀ N j : ℕ, 2*Y₀≤(2:ℝ)*(N:ℝ) → N≤A → 1≤j →
      let t := (2:ℝ)*(N:ℝ)
      let τ := Real.log (Real.log t / Real.exp (η*T))
      lo*τ≤(j:ℝ) → (j:ℝ)≤hi*τ →
      c*(min 1 (Real.exp (-δ*T)*Real.exp (γ*τ)))*t/Real.log t ≤
        ((((prattSeedPrimeDyad N).filter
          (fun q=>PrattIteratesSeedAt (2*A) e j q)).card):ℝ)

/-- The exact logarithmic cap and the choice of one nearby depth interval
give the clipped density input from the literal dyadic induction. -/
theorem pratt_iterates_capped_from_literal_dyadic_induction
    (η δ γ m lo hi D : ℝ)
    (hη : 0≤η) (hη' : η<1/6) (hlo : 0<lo) (hlm : lo<m)
    (hmh : m<(1-3*η)*hi) (hγ : 0<γ) (hδ : δ<(1-3*η)*γ) :
    ∃ a b : ℝ,0<a ∧ a<m ∧ m<b ∧
      (PrattIteratesLiteralDyadicInduction η δ γ lo hi D (fun x=>a<x ∧ x<b) →
       PrattIteratesCappedDyadDensity η δ D (fun x=>a<x ∧ x<b)) := by
  obtain ⟨a,b,T₀,ha,ham,hmb,hT₀,hW⟩ :=
    pratt_seed_preceding_depths_and_cap η δ γ m lo hi hη hη' hlo hlm hmh hγ hδ
  refine ⟨a,b,ha,ham,hmb,?_⟩
  rintro ⟨c,hc,hInd⟩
  refine ⟨c,hc,?_⟩
  have hT : Tendsto prattIteratesSeedClock atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hηs : 0<1-3*η := by linarith
  filter_upwards [hInd,hT.eventually_ge_atTop T₀,
    (hT.const_mul_atTop ha).eventually_ge_atTop 2,
    (hT.const_mul_atTop hηs).eventually_ge_atTop (Real.log 2),
    eventually_ge_atTop (2:ℕ)] with A hIA hTy haT hηT hA2
  dsimp only
  intro e he r hr hR i hiLo hiHi
  let T := prattIteratesSeedClock A
  let N := (2:ℕ)^i
  let t := (2:ℝ)*(N:ℝ)
  let τ := Real.log (Real.log t/Real.exp (η*T))
  have hT0 : 0<T := hT₀.trans_le hTy
  have hE : (a<(e.depth:ℝ)/T) ∧ (e.depth:ℝ)/T<b :=
    ((pratt_iterates_seed_choices_mem _ _ _ e).mp he).2.2.2.2.2.2
  have hK : a*T<(e.depth:ℝ) := (lt_div_iff₀ hT0).mp hE.1
  have hK3 : 3≤e.depth := Nat.succ_le_of_lt (by exact_mod_cast
    (show (2:ℝ)<(e.depth:ℝ) by linarith only [hK,haT]))
  have hj : 1≤e.depth-r := by omega
  have hJcast : ((e.depth-r:ℕ):ℝ) = (e.depth:ℝ)-(r:ℝ) := Nat.cast_sub (by omega)
  have hAt : (1:ℝ)<A := by exact_mod_cast (show 1<A by omega)
  have hClock : Real.exp (Real.exp T)=(A:ℝ) := by
    change Real.exp (Real.exp (Real.log (Real.log (A:ℝ))))=(A:ℝ)
    rw [Real.exp_log (Real.log_pos hAt),Real.exp_log (by linarith)]
  have hTL : Real.exp (Real.exp ((1-2*η)*T))≤t := by
    refine hiLo.trans ?_
    dsimp [t,N]
    nlinarith only [show (0:ℝ)≤((2^i:ℕ):ℝ) by positivity]
  have hTU : t≤Real.exp (Real.exp T) := by
    calc
      t ≤ Real.exp (Real.exp T/10) := by
        simpa only [t,N,pow_succ,Nat.cast_mul,Nat.cast_ofNat,mul_comm] using hiHi
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [Real.exp_pos T])
  have hN : N≤A := by
    rw [hClock] at hTU
    have H : (N:ℝ)≤t := by dsimp [t]; nlinarith only [show 0≤(N:ℝ) by positivity]
    exact_mod_cast H.trans hTU
  have hPos : 0<Real.log t := by
    have H := Real.log_le_log (Real.exp_pos _) hTL
    rw [Real.log_exp] at H
    exact (Real.exp_pos _).trans_le H
  have hτ : τ=Real.log (Real.log t)-η*T := by
    dsimp [τ]
    rw [Real.log_div hPos.ne' (Real.exp_pos _).ne',Real.log_exp]
  have hClockR := pratt_seed_actual_inner_clock η T t hη hTL hTU
  obtain ⟨hJ1,hJ2,hCap⟩ := hW T τ hTy (by rw [hτ]; exact hClockR.1)
    (by rw [hτ]; exact hClockR.2) e.depth r hE.1 hE.2 hR
  have hf : 2≤Real.exp ((1-3*η)*T) := by
    rw [←Real.exp_log (show (0:ℝ)<2 by norm_num)]
    exact Real.exp_le_exp.mpr hηT
  have hLower : 2*Real.exp (Real.exp (η*T))≤t := by
    apply le_trans _ hTL
    have h1 : 1≤Real.exp (η*T) := Real.one_le_exp (by positivity)
    have he : Real.exp (η*T)*Real.exp ((1-3*η)*T)=Real.exp ((1-2*η)*T) := by
      rw [←Real.exp_add]
      congr 1
      ring
    have h := mul_le_mul_of_nonneg_left hf (Real.exp_pos (η*T)).le
    rw [he] at h
    have hl : Real.log 2≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      2*Real.exp (Real.exp (η*T)) = Real.exp (Real.log 2+Real.exp (η*T)) := by
        rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [h,h1,hl])
  have H := hIA e he N (e.depth-r) hLower hN hj (by simpa only [hJcast] using hJ1.le)
    (by simpa only [hJcast] using hJ2.le)
  change c*(min 1 (Real.exp (-δ*T)*Real.exp (γ*τ)))*t/Real.log t ≤ _ at H
  rw [hCap,mul_one] at H
  have hN2 : 2≤N := by
    have h1 : 1≤Real.exp ((1-2*η)*T) := Real.one_le_exp (mul_nonneg (by linarith) hT0.le)
    have h2 : (1:ℝ)<Real.exp (Real.exp ((1-2*η)*T)) := Real.one_lt_exp_iff.mpr (Real.exp_pos _)
    exact Nat.succ_le_of_lt (by exact_mod_cast h2.trans_le hiLo)
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hNL : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  apply le_trans _ H
  change c*(N:ℝ)/Real.log (N:ℝ)≤c*t/Real.log t
  apply (div_le_div_iff₀ hNL hPos).mpr
  have hlogN : Real.log 2≤Real.log (N:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
  have hlogt : Real.log t≤2*Real.log (N:ℝ) := by
    dsimp [t]
    rw [Real.log_mul (by norm_num) hNp.ne']
    linarith only [hlogN]
  have H' := mul_le_mul_of_nonneg_left hlogt (show 0≤c*(N:ℝ) by positivity)
  dsimp [t]
  nlinarith only [H']

#print axioms pratt_iterates_capped_from_literal_dyadic_induction
end
end Pratt

