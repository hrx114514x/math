import Suite.PrattResumePressureExplicitInputs
import Suite.PrattResumeIteratesFactorBandPrime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter Classical
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 5500000

private theorem seed_ap_count_subtract (N q : ℕ) :
    (prattSeedDyadicAPCount N q:ℝ)=
      (prattProgressionPrimeCount (2*N) q:ℝ)-(prattProgressionPrimeCount N q:ℝ) := by
  let A (n : ℕ) := (Finset.Icc 1 n).filter (fun p=>p.Prime ∧ p%q=1)
  have hSub : A N⊆A (2*N) := by
    intro p hp
    obtain ⟨hI,hP⟩ := Finset.mem_filter.mp hp
    obtain ⟨hLo,hHi⟩ := Finset.mem_Icc.mp hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hLo,by omega⟩,hP⟩
  have E : (prattSeedPrimeDyad N).filter (fun p=>p%q=1)=A (2*N) \ A N := by
    ext p
    simp only [prattSeedPrimeDyad,A,Finset.mem_filter,Finset.mem_Ioc,Finset.mem_Icc,Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨⟨hLo,hHi⟩,hP⟩,hr⟩
      exact ⟨⟨⟨by omega,hHi⟩,hP,hr⟩,fun H=> by have := H.1.2; omega⟩
    · rintro ⟨⟨⟨h1,hHi⟩,hP,hr⟩,hNot⟩
      have hLo : N<p := by by_contra! h; exact hNot ⟨⟨h1,h⟩,hP,hr⟩
      exact ⟨⟨⟨hLo,hHi⟩,hP⟩,hr⟩
  unfold prattSeedDyadicAPCount prattProgressionPrimeCount
  change (((prattSeedPrimeDyad N).filter (fun p=>p%q=1)).card:ℝ)=
    ((A (2*N)).card:ℝ)-((A N).card:ℝ)
  rw [E,Finset.card_sdiff hSub,Nat.cast_sub (Finset.card_le_card hSub)]


/-- Literal P produces the true top dyad's weighted first moment
row with its native relative precision, rather than just a fixed
lower constant. Both dyad endpoint errors remain accounted for. -/
theorem pratt_seed_P_top_dyad_relative (hP : PrattProgressionP) (η R D : ℝ)
    (hη : 0<η) (hη1 : η<1) (hR : 1+η<R) (hD : 0<D) :
    ∃ C : ℝ,0≤C ∧ ∃ Q₀ : ℕ,∀ Q≥Q₀,
      ∃ E : Finset ℕ,
        E⊆((Finset.Icc (Q+1) (2*Q)).filter Nat.Prime) ∧
        (E.card:ℝ)≤C*(Q:ℝ)/(Real.log (Q:ℝ))^D ∧
        ∀ q, q.Prime → Q<q → q≤2*Q → q∉E → ∀ N : ℕ,
          2≤N → (q:ℝ)^(1+η)≤(N:ℝ) → (2:ℝ)*(N:ℝ)≤(q:ℝ)^R →
          |(prattSeedDyadicAPCount N q:ℝ)-(N:ℝ)/((q:ℝ)*Real.log (N:ℝ))|≤
            (3*C*(Real.log (q:ℝ))^(-(1/20:ℝ))+2*Real.log 2/Real.log (N:ℝ))*
              ((N:ℝ)/((q:ℝ)*Real.log (N:ℝ))) := by
  obtain ⟨C,hC,Q₀,hQ₀⟩ := hP η R D hη hη1 hR hD
  refine ⟨C,hC,Q₀,?_⟩
  intro Q hQ
  obtain ⟨E,hE,hEC,hGood⟩ := hQ₀ Q hQ
  refine ⟨E,hE,hEC,?_⟩
  intro q hq hQq hqQ hqE N hN hLo hHi
  let V := Real.log (N:ℝ)
  let V' := Real.log (2*(N:ℝ))
  let A := (N:ℝ)/((q:ℝ)*V)
  let B := 2*(N:ℝ)/((q:ℝ)*V')
  let δ := C*(Real.log (q:ℝ))^(-(1/20:ℝ))
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq.pos
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hV : 0<V := Real.log_pos hN1
  have hVeq : V'=V+Real.log 2 := by dsimp [V',V]; rw [Real.log_mul (by norm_num) hN0.ne']; ring
  have hVle : V≤V' := by linarith only [hVeq,hl.le]
  have hV' : 0<V' := hV.trans_le hVle
  have hA : 0≤A := by dsimp [A]; positivity
  have hδ : 0≤δ := by
    have hh : (1:ℝ)<q := by exact_mod_cast hq.one_lt
    have HH := Real.log_pos hh
    dsimp [δ]; positivity
  have he := hGood q hq hQq hqQ hqE
  have H1 := he N hLo ((show (N:ℝ)≤2*(N:ℝ) by linarith).trans hHi)
  have H2 := he (2*N) (hLo.trans (by push_cast; linarith)) (by push_cast; exact hHi)
  push_cast at H2
  change |(prattProgressionPrimeCount N q:ℝ)-A|≤δ*A at H1
  change |(prattProgressionPrimeCount (2*N) q:ℝ)-B|≤δ*B at H2
  have hB : B≤2*A := by
    calc
      _ ≤ 2*(N:ℝ)/((q:ℝ)*V) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hVle hq0.le)
      _ = _ := by dsimp [A]; ring
  have hBA : B-2*A=-(2*Real.log 2/V')*A := by
    dsimp [B,A]
    field_simp [hq0.ne',hV.ne',hV'.ne']
    rw [hVeq]
    ring
  have hAbs : |B-2*A|≤(2*Real.log 2/V)*A := by
    rw [hBA,neg_mul,abs_neg,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hV hVle) hA
  rw [seed_ap_count_subtract]
  change |(prattProgressionPrimeCount (2*N) q:ℝ)-(prattProgressionPrimeCount N q:ℝ)-A|≤_
  rw [show (prattProgressionPrimeCount (2*N) q:ℝ)-(prattProgressionPrimeCount N q:ℝ)-A=
    (((prattProgressionPrimeCount (2*N) q:ℝ)-B)-((prattProgressionPrimeCount N q:ℝ)-A))+(B-2*A) by ring]
  apply (abs_add_le _ _).trans
  have HM : |(((prattProgressionPrimeCount (2*N) q:ℝ)-B)-((prattProgressionPrimeCount N q:ℝ)-A))|≤δ*B+δ*A := by
    have H := abs_add_le ((prattProgressionPrimeCount (2*N) q:ℝ)-B) (-((prattProgressionPrimeCount N q:ℝ)-A))
    rw [abs_neg] at H
    exact H.trans (add_le_add H2 H1)
  have H := add_le_add HM hAbs
  apply H.trans
  have H' := mul_le_mul_of_nonneg_left hB hδ
  change δ*B+δ*A+2*Real.log 2/V*A≤(3*C*Real.log (q:ℝ)^(-(1/20:ℝ))+2*Real.log 2/V)*A
  have hE : 3*C*Real.log (q:ℝ)^(-(1/20:ℝ))=3*δ := by dsimp [δ]; ring
  rw [hE]
  linarith only [H']

#print axioms pratt_seed_P_top_dyad_relative
end
end Pratt

