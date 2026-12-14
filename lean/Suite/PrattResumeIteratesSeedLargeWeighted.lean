import Suite.PrattResumeIteratesSeedLargeMRaw

namespace Pratt
open Filter Classical
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 7000000

def prattSeedLargeFirstSeparationMultipliers (P q r : ℕ) (ξ : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (2*P)).filter (fun m=>(P:ℝ)^ξ≤(m:ℝ) ∧ (q*r*m+1).Prime ∧ q*r*m+1≤2*P)

/-- Interior large-m collision sum at one level. Both genuine
prefix counts are retained, hence the squared reciprocal mass. -/
theorem pratt_seed_large_m_weighted_interior (b : ℝ) (hb : 0<b) :
    ∃ C : ℝ,0<C ∧ ∀ ξ : ℝ,0<ξ→∀ᶠ P : ℕ in atTop,
      ∀ (B : ℝ) (U : Finset ℕ) (w f : ℕ→ℝ), 0≤B →
      (∀ q∈U,q.Prime ∧ (P:ℝ)^b≤(q:ℝ) ∧ 0≤w q) →
      (∀ r : ℕ, 0<r → r≤2*P → f r≤B*(P:ℝ)/(Real.log (P:ℝ)*(r:ℝ))) →
      (∑ q∈U,∑ r∈U,∑ m∈prattSeedLargeFirstSeparationMultipliers P q r ξ,
        w q*w r*f (q*r*m+1))≤
          C*B*((P:ℝ)/Real.log (P:ℝ))*(∑ q∈U,w q/(q:ℝ))^2/ξ := by
  obtain ⟨C,hC,hRows⟩ := pratt_seed_companion_large_m_raw_rows b hb
  refine ⟨C,hC,?_⟩
  intro ξ hξ
  filter_upwards [hRows ξ hξ,eventually_ge_atTop (2:ℕ)] with P hR hP
  intro B U w f hB hU hF
  let V := Real.log (P:ℝ)
  let S := ∑ q∈U,w q/(q:ℝ)
  let D := C*B*(P:ℝ)/(V*ξ)
  have hV : 0<V := Real.log_pos (by exact_mod_cast (show 1<P by omega))
  have hPoint (q : ℕ) (hq : q∈U) (r : ℕ) (hr : r∈U) :
      (∑ m∈prattSeedLargeFirstSeparationMultipliers P q r ξ,w q*w r*f (q*r*m+1))≤
        D*(w q/(q:ℝ))*(w r/(r:ℝ)) := by
    let A := prattSeedLargeFirstSeparationMultipliers P q r ξ
    have ha (m : ℕ) (hm : m∈A) : (P:ℝ)^ξ≤(m:ℝ) ∧ (q*r*m+1).Prime ∧ q*r*m+1≤2*P :=
      (Finset.mem_filter.mp hm).2
    obtain ⟨hqP,hqsc,hqw⟩ := hU q hq
    obtain ⟨hrP,hrsc,hrw⟩ := hU r hr
    have hq0 : (0:ℝ)<q := by exact_mod_cast hqP.pos
    have hr0 : (0:ℝ)<r := by exact_mod_cast hrP.pos
    let E := w q*w r*(B*(P:ℝ)/V)
    have hE : 0≤E := by dsimp [E]; positivity
    have hRaw := (hR q r A hqP hrP hqsc hrsc ha).2
    have hEach (m : ℕ) (hm : m∈A) : w q*w r*f (q*r*m+1)≤ E*(1/((q*r*m+1:ℕ):ℝ)) := by
      have H := mul_le_mul_of_nonneg_left (hF (q*r*m+1) (by omega) (ha m hm).2.2)
        (mul_nonneg hqw hrw)
      refine H.trans_eq ?_
      dsimp [E]
      rw [←div_div]
      ring
    apply (Finset.sum_le_sum hEach).trans
    rw [←Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left hRaw hE).trans_eq
    dsimp [E,D]
    field_simp [hξ.ne',hV.ne',hq0.ne',hr0.ne']
    ring
  have H := Finset.sum_le_sum (s:=U) (fun q hq=>Finset.sum_le_sum (s:=U)
    (fun r hr=>hPoint q hq r hr))
  apply H.trans_eq
  have he : (∑ q∈U,∑ r∈U,D*(w q/(q:ℝ))*(w r/(r:ℝ)))=D*S*S := by
    dsimp [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  rw [he]
  dsimp [D,S]
  field_simp [hξ.ne',hV.ne']
  ring

#print axioms pratt_seed_large_m_weighted_interior
/-- Terminal large-m collision sum at one level. Both genuine
prefix counts are retained, hence the squared reciprocal mass. -/
theorem pratt_seed_large_m_weighted_terminal (b : ℝ) (hb : 0<b) :
    ∃ C : ℝ,0<C ∧ ∀ ξ : ℝ,0<ξ→∀ᶠ P : ℕ in atTop,
      ∀ (B : ℝ) (U : Finset ℕ) (w f : ℕ→ℝ), 0≤B →
      (∀ q∈U,q.Prime ∧ (P:ℝ)^b≤(q:ℝ) ∧ 0≤w q) →
      (∀ r : ℕ, 0<r → r≤2*P → f r≤B) →
      (∑ q∈U,∑ r∈U,∑ m∈prattSeedLargeFirstSeparationMultipliers P q r ξ,
        w q*w r*f (q*r*m+1))≤
          C*B*((P:ℝ)/Real.log (P:ℝ))*(∑ q∈U,w q/(q:ℝ))^2/ξ := by
  obtain ⟨C,hC,hRows⟩ := pratt_seed_companion_large_m_raw_rows b hb
  refine ⟨C,hC,?_⟩
  intro ξ hξ
  filter_upwards [hRows ξ hξ,eventually_ge_atTop (2:ℕ)] with P hR hP
  intro B U w f hB hU hF
  let V := Real.log (P:ℝ)
  let S := ∑ q∈U,w q/(q:ℝ)
  let D := C*B*(P:ℝ)/(V*ξ)
  have hV : 0<V := Real.log_pos (by exact_mod_cast (show 1<P by omega))
  have hPoint (q : ℕ) (hq : q∈U) (r : ℕ) (hr : r∈U) :
      (∑ m∈prattSeedLargeFirstSeparationMultipliers P q r ξ,w q*w r*f (q*r*m+1))≤
        D*(w q/(q:ℝ))*(w r/(r:ℝ)) := by
    let A := prattSeedLargeFirstSeparationMultipliers P q r ξ
    have ha (m : ℕ) (hm : m∈A) : (P:ℝ)^ξ≤(m:ℝ) ∧ (q*r*m+1).Prime ∧ q*r*m+1≤2*P :=
      (Finset.mem_filter.mp hm).2
    obtain ⟨hqP,hqsc,hqw⟩ := hU q hq
    obtain ⟨hrP,hrsc,hrw⟩ := hU r hr
    have hq0 : (0:ℝ)<q := by exact_mod_cast hqP.pos
    have hr0 : (0:ℝ)<r := by exact_mod_cast hrP.pos
    let E := w q*w r*B
    have hE : 0≤E := by dsimp [E]; positivity
    have hRaw := (hR q r A hqP hrP hqsc hrsc ha).1
    have hEach (m : ℕ) (hm : m∈A) : w q*w r*f (q*r*m+1)≤ E :=
      mul_le_mul_of_nonneg_left (hF (q*r*m+1) (by omega) (ha m hm).2.2) (mul_nonneg hqw hrw)
    apply (Finset.sum_le_sum hEach).trans
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm ((A.card:ℕ):ℝ)]
    apply (mul_le_mul_of_nonneg_left hRaw hE).trans_eq
    dsimp [E,D]
    field_simp [hξ.ne',hV.ne',hq0.ne',hr0.ne']
    ring
  have H := Finset.sum_le_sum (s:=U) (fun q hq=>Finset.sum_le_sum (s:=U)
    (fun r hr=>hPoint q hq r hr))
  apply H.trans_eq
  have he : (∑ q∈U,∑ r∈U,D*(w q/(q:ℝ))*(w r/(r:ℝ)))=D*S*S := by
    dsimp [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  rw [he]
  dsimp [D,S]
  field_simp [hξ.ne',hV.ne']
  ring

#print axioms pratt_seed_large_m_weighted_interior
end
end Pratt

