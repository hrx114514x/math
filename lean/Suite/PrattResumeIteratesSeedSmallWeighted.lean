import Suite.PrattResumeIteratesSeedSmallMRaw
import Suite.PrattResumeTotientHarmonic

namespace Pratt
open Filter Classical
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 7000000

def prattSeedSmallFirstSeparationChildren (P m p : ℕ) (U : Finset ℕ) : Finset ℕ :=
  U.filter (fun q=>p≠q ∧ (m*p*q+1).Prime ∧ m*p*q+1≤2*P)

/-- Interior small-m collision sum at one first separation level.
The only suffix premise is the standalone true-root reciprocal
envelope. The two-class arithmetic and sum over φ(m) are proved. -/
theorem pratt_seed_small_m_weighted_interior (b : ℝ) (hb : 0<b) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℕ in atTop,
      ∀ (M₀ : ℕ) (ξ B W : ℝ) (U : Finset ℕ) (w f : ℕ→ℝ),
      0<M₀ → (M₀:ℝ)≤2*(P:ℝ)^ξ → 0≤ξ → 0≤B → 0≤W →
      (∀ q∈U,q.Prime ∧ (P:ℝ)^b≤(q:ℝ) ∧ 0≤w q ∧ w q≤W) →
      (∀ r : ℕ, 0<r → r≤2*P → f r≤B*(P:ℝ)/(Real.log (P:ℝ)*(r:ℝ))) →
      (∑ m∈Finset.Icc 1 M₀, ∑ p∈U, ∑ q∈prattSeedSmallFirstSeparationChildren P m p U,
        w p*w q*f (m*p*q+1))≤
          C*W*B*((P:ℝ)/Real.log (P:ℝ))*(ξ+1/Real.log (P:ℝ))*(∑ p∈U,w p/(p:ℝ)) := by
  obtain ⟨K,hK,hRows⟩ := pratt_seed_companion_small_m_raw_rows b hb
  let C := K*Real.exp 1*(1+Real.log 2)
  have hL2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hRows,eventually_ge_atTop (2:ℕ)] with P hR hP
  intro M₀ ξ B W U w f hM hRange hξ hB hW hU hF
  let V := Real.log (P:ℝ)
  let S := ∑ p∈U,w p/(p:ℝ)
  let D := W*B*K*(P:ℝ)/V^2
  let T := Finset.Icc 1 M₀
  have hP0 : (0:ℝ)<P := by exact_mod_cast (show 0<P by omega)
  have hV : 0<V := Real.log_pos (by exact_mod_cast (show 1<P by omega))
  have hS : 0≤S := Finset.sum_nonneg (fun p hp=>div_nonneg (hU p hp).2.2.1 (by positivity))
  have hD : 0≤D := by dsimp [D]; positivity
  have hPoint (m : ℕ) (hm : m∈T) (p : ℕ) (hp : p∈U) :
      (∑ q∈prattSeedSmallFirstSeparationChildren P m p U,w p*w q*f (m*p*q+1))≤
        D*(w p/(p:ℝ))*(1/(m.totient:ℝ)) := by
    let Q := prattSeedSmallFirstSeparationChildren P m p U
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hm0 : 0<m := by omega
    have hmR : (0:ℝ)<m := by exact_mod_cast hm0
    have hφ : (0:ℝ)<m.totient := by exact_mod_cast Nat.totient_pos.mpr hm0
    have hpR : (0:ℝ)<p := by exact_mod_cast (hU p hp).1.pos
    have hW₀ (q : ℕ) (hq : q∈Q) :
        (P:ℝ)^b≤(q:ℝ) ∧ q.Prime ∧ (m*p*q+1).Prime ∧ m*p*q+1≤2*P := by
      obtain ⟨hqU,_,hqP,hqN⟩ := Finset.mem_filter.mp hq
      exact ⟨(hU q hqU).2.1,(hU q hqU).1,hqP,hqN⟩
    have hRaw := (hR m p Q hm0 (hU p hp).1 hW₀).2
    let E := w p*W*B*(P:ℝ)/(V*((m:ℝ)*(p:ℝ)))
    have hE : 0≤E := by
      have := (hU p hp).2.2.1
      dsimp [E]
      positivity
    have hQ (q : ℕ) (hq : q∈Q) : w p*w q*f (m*p*q+1)≤E*(1/(q:ℝ)) := by
      obtain ⟨hqU,_,hqP,hqN⟩ := Finset.mem_filter.mp hq
      have hq0 : (0:ℝ)<q := by exact_mod_cast (hU q hqU).1.pos
      have hw0 := (hU p hp).2.2.1
      have hv0 := (hU q hqU).2.2.1
      have hvU := (hU q hqU).2.2.2
      have hFV := hF (m*p*q+1) (by omega) hqN
      have hDen : V*((m:ℝ)*(p:ℝ)*(q:ℝ))≤V*((m*p*q+1:ℕ):ℝ) := by
        push_cast
        nlinarith only [hV.le]
      have hUp := div_le_div_of_nonneg_left (show 0≤B*(P:ℝ) by positivity) (by positivity) hDen
      have hFU := hFV.trans hUp
      have hNU : 0≤B*(P:ℝ)/(V*((m:ℝ)*(p:ℝ)*(q:ℝ))) := by positivity
      have hQW := mul_le_mul hFU hvU hv0 hNU
      have H := mul_le_mul_of_nonneg_left hQW hw0
      calc
        _ = w p*(f (m*p*q+1)*w q) := by ring
        _ ≤ _ := H
        _ = _ := by dsimp [E]; field_simp [hV.ne',hmR.ne',hpR.ne',hq0.ne']; ring
    apply (Finset.sum_le_sum hQ).trans
    rw [←Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left hRaw hE).trans_eq
    dsimp [E,D,V]
    field_simp [hmR.ne',hpR.ne',hφ.ne',hV.ne']
    ring
  have hBound := Finset.sum_le_sum (s:=T) (fun m hm=>Finset.sum_le_sum (s:=U)
    (fun p hp=>hPoint m hm p hp))
  apply hBound.trans
  have hEq : (∑ m∈T,∑ p∈U,D*(w p/(p:ℝ))*(1/(m.totient:ℝ)))=
      (D*S)*(∑ m∈T,1/(m.totient:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    dsimp [S]
    rw [Finset.mul_sum,Finset.sum_mul]
  rw [hEq]
  have hTot := pratt_totient_harmonic_upper M₀ hM
  have Mpos : (0:ℝ)<M₀ := by exact_mod_cast hM
  have hLg := Real.log_le_log Mpos hRange
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hP0 ξ).ne',Real.log_rpow hP0] at hLg
  have hT' : 1+Real.log (M₀:ℝ)≤(1+Real.log 2)*(1+ξ*V) := by
    have H := mul_nonneg hL2.le (mul_nonneg hξ hV.le)
    nlinarith only [hLg,H]
  have H₂ := hTot.trans (mul_le_mul_of_nonneg_left hT' (Real.exp_pos 1).le)
  apply (mul_le_mul_of_nonneg_left H₂ (show 0≤D*S by positivity)).trans_eq
  dsimp [D,C]
  field_simp [hV.ne']
  ring

#print axioms pratt_seed_small_m_weighted_interior
/-- Terminal small-m collision sum at one first separation level.
The only suffix premise is the standalone true-root uniform
envelope. The two-class arithmetic and sum over φ(m) are proved. -/
theorem pratt_seed_small_m_weighted_terminal (b : ℝ) (hb : 0<b) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℕ in atTop,
      ∀ (M₀ : ℕ) (ξ B W : ℝ) (U : Finset ℕ) (w f : ℕ→ℝ),
      0<M₀ → (M₀:ℝ)≤2*(P:ℝ)^ξ → 0≤ξ → 0≤B → 0≤W →
      (∀ q∈U,q.Prime ∧ (P:ℝ)^b≤(q:ℝ) ∧ 0≤w q ∧ w q≤W) →
      (∀ r : ℕ, 0<r → r≤2*P → f r≤B) →
      (∑ m∈Finset.Icc 1 M₀, ∑ p∈U, ∑ q∈prattSeedSmallFirstSeparationChildren P m p U,
        w p*w q*f (m*p*q+1))≤
          C*W*B*((P:ℝ)/Real.log (P:ℝ))*(ξ+1/Real.log (P:ℝ))*(∑ p∈U,w p/(p:ℝ)) := by
  obtain ⟨K,hK,hRows⟩ := pratt_seed_companion_small_m_raw_rows b hb
  let C := K*Real.exp 1*(1+Real.log 2)
  have hL2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hRows,eventually_ge_atTop (2:ℕ)] with P hR hP
  intro M₀ ξ B W U w f hM hRange hξ hB hW hU hF
  let V := Real.log (P:ℝ)
  let S := ∑ p∈U,w p/(p:ℝ)
  let D := W*B*K*(P:ℝ)/V^2
  let T := Finset.Icc 1 M₀
  have hP0 : (0:ℝ)<P := by exact_mod_cast (show 0<P by omega)
  have hV : 0<V := Real.log_pos (by exact_mod_cast (show 1<P by omega))
  have hS : 0≤S := Finset.sum_nonneg (fun p hp=>div_nonneg (hU p hp).2.2.1 (by positivity))
  have hD : 0≤D := by dsimp [D]; positivity
  have hPoint (m : ℕ) (hm : m∈T) (p : ℕ) (hp : p∈U) :
      (∑ q∈prattSeedSmallFirstSeparationChildren P m p U,w p*w q*f (m*p*q+1))≤
        D*(w p/(p:ℝ))*(1/(m.totient:ℝ)) := by
    let Q := prattSeedSmallFirstSeparationChildren P m p U
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hm0 : 0<m := by omega
    have hmR : (0:ℝ)<m := by exact_mod_cast hm0
    have hφ : (0:ℝ)<m.totient := by exact_mod_cast Nat.totient_pos.mpr hm0
    have hpR : (0:ℝ)<p := by exact_mod_cast (hU p hp).1.pos
    have hW₀ (q : ℕ) (hq : q∈Q) :
        (P:ℝ)^b≤(q:ℝ) ∧ q.Prime ∧ (m*p*q+1).Prime ∧ m*p*q+1≤2*P := by
      obtain ⟨hqU,_,hqP,hqN⟩ := Finset.mem_filter.mp hq
      exact ⟨(hU q hqU).2.1,(hU q hqU).1,hqP,hqN⟩
    have hRaw := (hR m p Q hm0 (hU p hp).1 hW₀).1
    let E := w p*W*B
    have hE : 0≤E := by
      have := (hU p hp).2.2.1
      dsimp [E]
      positivity
    have hQ (q : ℕ) (hq : q∈Q) : w p*w q*f (m*p*q+1)≤E := by
      obtain ⟨hqU,_,hqP,hqN⟩ := Finset.mem_filter.mp hq
      have hFV := hF (m*p*q+1) (by omega) hqN
      have hProd := mul_le_mul hFV (hU q hqU).2.2.2 (hU q hqU).2.2.1 hB
      have H := mul_le_mul_of_nonneg_left hProd (hU p hp).2.2.1
      calc
        _ = w p*(f (m*p*q+1)*w q) := by ring
        _ ≤ _ := H
        _ = E := by dsimp [E]; ring
    apply (Finset.sum_le_sum hQ).trans
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm ((Q.card:ℕ):ℝ)]
    apply (mul_le_mul_of_nonneg_left hRaw hE).trans_eq
    dsimp [E,D,V]
    field_simp [hmR.ne',hpR.ne',hφ.ne',hV.ne']
    ring
  have hBound := Finset.sum_le_sum (s:=T) (fun m hm=>Finset.sum_le_sum (s:=U)
    (fun p hp=>hPoint m hm p hp))
  apply hBound.trans
  have hEq : (∑ m∈T,∑ p∈U,D*(w p/(p:ℝ))*(1/(m.totient:ℝ)))=
      (D*S)*(∑ m∈T,1/(m.totient:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    dsimp [S]
    rw [Finset.mul_sum,Finset.sum_mul]
  rw [hEq]
  have hTot := pratt_totient_harmonic_upper M₀ hM
  have Mpos : (0:ℝ)<M₀ := by exact_mod_cast hM
  have hLg := Real.log_le_log Mpos hRange
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hP0 ξ).ne',Real.log_rpow hP0] at hLg
  have hT' : 1+Real.log (M₀:ℝ)≤(1+Real.log 2)*(1+ξ*V) := by
    have H := mul_nonneg hL2.le (mul_nonneg hξ hV.le)
    nlinarith only [hLg,H]
  have H₂ := hTot.trans (mul_le_mul_of_nonneg_left hT' (Real.exp_pos 1).le)
  apply (mul_le_mul_of_nonneg_left H₂ (show 0≤D*S by positivity)).trans_eq
  dsimp [D,C]
  field_simp [hV.ne']
  ring

#print axioms pratt_seed_small_m_weighted_interior
end
end Pratt

