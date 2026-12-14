import Suite.PrattResumeEarlyLongExceptionalSum

namespace Pratt
open Filter Classical
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

def prattEarlyActualLongBadCost (z σ : ℝ) (Good : ℕ→Prop) (q : ℕ) : ℝ :=
  if q.Prime ∧ ¬Good q then prattEarlySeriesTerm z σ q*prattEarlyActualLongRow σ q else 0

/-- One actual global long-source gate from the source P. Every bad
prime source, with its true early-mass and unrestricted infinite
long row payment, is summable. Finite initial labels need no asymptotic
estimate. The dyadic cardinal argument uses precision six in P. -/
theorem pratt_early_actual_long_gate_and_bad_summable
    (P : PrattProgressionP) (z σ ε : ℝ)
    (z0 : 0≤z) (z1 : z≤1) (s0 : 0<σ) (e0 : 0<ε) :
    ∃ Good : ℕ→Prop,
      (∀ q,Good q→q.Prime ∧ prattEarlyActualLongRow σ q≤1/σ+ε) ∧
      Summable (prattEarlyActualLongBadCost z σ Good) := by
  classical
  obtain ⟨C,HC,Q₀,R⟩:=pratt_early_long_row_one_tsum P σ ε 6 s0 e0 (by norm_num)
  obtain ⟨A,HA,PA⟩:=pratt_early_long_exception_point_bound z σ z0 z1 s0
  have Sel (i : ℕ) : ∃ E : Finset ℕ,Q₀≤(2:ℕ)^i →
      (E.card:ℝ)≤C*((2:ℕ)^i:ℕ)/(Real.log ((2:ℕ)^i:ℕ))^6 ∧
      ∀ q : ℕ,q.Prime → (2:ℕ)^i<q → q≤2*(2:ℕ)^i → q∉E →
        prattEarlyActualLongRow σ q≤1/σ+ε := by
    by_cases h : Q₀≤(2:ℕ)^i
    · obtain ⟨E,CE,re⟩:=R (2^i) h
      refine ⟨E,fun _=>⟨?_,?_⟩⟩
      · simpa only [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast] using CE
      · intro q qp low up nq
        exact (re q qp low up nq).2
    · exact ⟨∅,fun k=>(h k).elim⟩
  choose E LE using Sel
  let Good (q : ℕ) := q.Prime ∧ Q₀≤(2:ℕ)^(prattEarlyDyadIndex q) ∧ q∉E (prattEarlyDyadIndex q)
  let Cost := prattEarlyActualLongBadCost z σ Good
  have Cost0 (q : ℕ) : 0≤Cost q := by
    unfold Cost prattEarlyActualLongBadCost
    split_ifs with h
    · exact mul_nonneg (pratt_early_series_term_nonneg z σ z0 q)
        (pratt_early_actual_long_row_nonneg σ q h.1)
    · rfl
  refine ⟨Good,?_,?_⟩
  · intro q h
    obtain ⟨P,Q,E0⟩:=h
    have M:=Finset.mem_Ioc.mp (pratt_early_dyad_index_window q P.two_le)
    exact ⟨P,(LE _ Q).2 q P M.1 M.2 E0⟩
  have l0 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have Lo (q : ℕ) (qlt : q<2) : Cost q=0 := by
    unfold Cost prattEarlyActualLongBadCost
    apply if_neg
    intro h
    have W:=h.1.two_le
    omega
  apply pratt_early_summable_from_dyads Cost Cost0 Lo
    (C*A*4/(Real.log 2)^4) (by positivity)
  filter_upwards [eventually_ge_atTop (max Q₀ 1)] with i hi
  let Q : ℕ := 2^i
  let u := Real.log (Q:ℝ)
  have i0 : 1 ≤ i := (le_max_right _ _).trans hi
  have inc (k : ℕ) : k+1≤(2:ℕ)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      omega
  have q0 : 0<(Q:ℝ) := by positivity
  have Qbig : Q₀≤Q := (le_max_left _ _).trans (hi.trans ((Nat.le_succ i).trans (inc i)))
  have U : u=(i:ℝ)*Real.log 2 := by
    unfold u Q
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have ilo : (1:ℝ) ≤ i := by exact_mod_cast i0
  have ul : Real.log 2≤u := by simpa only [U,one_mul] using mul_le_mul_of_nonneg_right ilo l0.le
  have u0 : 0<u := l0.trans_le ul
  let S := (Finset.Ioc Q (2*Q)).filter (fun q=>q.Prime∧¬Good q)
  have SE : S⊆E i := by
    intro q qs
    obtain ⟨qh,hp,bad⟩:=Finset.mem_filter.mp qs
    have ix : prattEarlyDyadIndex q=i := pratt_early_dyad_index_unique i q qh
    by_contra nin
    exact bad ⟨hp,ix.symm ▸ Qbig,ix.symm ▸ nin⟩
  have CostB (q : ℕ) (hq : q∈S) :
      prattEarlySeriesTerm z σ q*prattEarlyActualLongRow σ q≤A*(2*u)^2/(Q:ℝ) := by
    obtain ⟨qh,hp,_⟩:=Finset.mem_filter.mp hq
    obtain ⟨lo,up⟩:=Finset.mem_Ioc.mp qh
    have T : (q:ℝ)≤2*(Q:ℝ) := by exact_mod_cast up
    have qpos : (0:ℝ)<q := by exact_mod_cast hp.pos
    have ln : 0≤Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have L : Real.log (q:ℝ)≤2*u := by
      calc
        _≤Real.log (2*(Q:ℝ)) := Real.log_le_log qpos T
        _=Real.log 2+u := Real.log_mul (by norm_num : (2:ℝ)≠0) q0.ne'
        _≤_ := by linarith only [ul]
    have W := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ln L 2) HA
    exact (PA q hp).trans ((div_le_div_of_nonneg_right W qpos.le).trans
      (div_le_div_of_nonneg_left (by positivity : 0≤A*(2*u)^2) q0 (by exact_mod_cast lo.le)))
  have EC : ((E i).card:ℝ)≤C*(Q:ℝ)/u^6 := (LE i Qbig).1
  have SC : (S.card:ℝ)≤(E i).card := by exact_mod_cast Finset.card_le_card SE
  change (∑ q∈Finset.Ioc Q (2*Q),Cost q)≤_
  calc
    _=∑ q∈S,prattEarlySeriesTerm z σ q*prattEarlyActualLongRow σ q := by
      unfold Cost prattEarlyActualLongBadCost S
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q _
      by_cases G : q.Prime∧¬Good q <;> simp [G]
    _≤∑ _q∈S,A*(2*u)^2/(Q:ℝ) := Finset.sum_le_sum CostB
    _=(S.card:ℝ)*(A*(2*u)^2/(Q:ℝ)) := by simp [nsmul_eq_mul]
    _≤(C*(Q:ℝ)/u^6)*(A*(2*u)^2/(Q:ℝ)) :=
      mul_le_mul_of_nonneg_right (SC.trans EC) (by positivity)
    _=C*A*4/u^4 := by field_simp [q0.ne',u0.ne'] <;> ring
    _=_ := by
      rw [U,mul_pow]
      field_simp [show (i:ℝ)≠0 by positivity,l0.ne'] <;> ring_nf <;> simp

#print axioms pratt_early_actual_long_gate_and_bad_summable
end
end Pratt
