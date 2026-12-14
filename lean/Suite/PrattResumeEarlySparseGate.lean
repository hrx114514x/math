import Suite.PrattResumeEarlySparseIntermediateMoment

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

def prattEarlyCanonicalDyad (q : ℕ) : ℕ := 2^((q-1).log2)

/-- Place independently selected sparse dyadic exceptions on one
genuine global prime gate, without losing their dyadic cardinality. -/
theorem pratt_early_sparse_gate_from_parallel_moment :
    ∃ c : ℝ,0<c ∧ ∃ Good : ℕ→Prop,
      (∀ᶠ i : ℕ in atTop,
        let Q := (2:ℕ)^i
        ((((Finset.Ioc Q (2*Q)).filter (fun q=>q.Prime ∧ ¬Good q)).card):ℝ) ≤
          (Q:ℝ)*Real.exp (-c*(Real.log (Q:ℝ))^(1/16:ℝ))) ∧
      (∀ q,Good q→q.Prime ∧
        ∀ A : Finset ℕ,
          (∀ m∈A,(m*q+1).Prime ∧ (Real.log (q:ℝ))^2<(m:ℝ) ∧
            Real.log (m:ℝ)<(Real.log (q:ℝ))^(3/4:ℝ)) →
          (∑ m∈A,1/(m:ℝ))≤2*(Real.log (q:ℝ))^(-(1/32:ℝ))) := by
  obtain ⟨c,hc,hRows⟩ := pratt_early_sparse_intermediate_from_moment
  obtain ⟨Q₀,hRows⟩ := eventually_atTop.mp hRows
  let Q₁ := max 2 Q₀
  have hSel (Q : ℕ) : ∃ E : Finset ℕ,Q₁≤Q →
      E⊆(Finset.Ioc Q (2*Q)).filter Nat.Prime ∧
      (E.card:ℝ)≤(Q:ℝ)*Real.exp (-c*(Real.log (Q:ℝ))^(1/16:ℝ)) ∧
      ∀ q,q.Prime→Q<q→q≤2*Q→q∉E→∀ A : Finset ℕ,
        (∀ m∈A, (m*q+1).Prime ∧ (Real.log (q:ℝ))^2<(m:ℝ) ∧
          Real.log (m:ℝ)≤(Real.log (q:ℝ))^(3/4:ℝ)) →
          (∑ m∈A,1/(m:ℝ))≤(Real.log (Q:ℝ))^(-(1/32:ℝ)) := by
    by_cases hQ : Q₁≤Q
    · obtain ⟨E,hE,hEC,hER⟩ := hRows Q ((le_max_right _ _).trans hQ)
      exact ⟨E,fun _=>⟨hE,hEC,hER⟩⟩
    · exact ⟨∅,fun h=>(hQ h).elim⟩
  choose E hE using hSel
  let G := fun q : ℕ=>q.Prime ∧ Q₁≤prattEarlyCanonicalDyad q ∧ q∉E (prattEarlyCanonicalDyad q)
  have hCan (q : ℕ) (hq : q.Prime) : prattEarlyCanonicalDyad q<q ∧ q≤2*prattEarlyCanonicalDyad q := by
    unfold prattEarlyCanonicalDyad
    have h₁ := Nat.log2_self_le (by have := hq.two_le; omega : q-1≠0)
    have h₂ : q-1<2^((q-1).log2+1) := Nat.lt_log2_self
    rw [pow_succ,mul_comm] at h₂
    omega
  have hAt (i q : ℕ) (hL : 2^i<q) (hU : q≤2*(2^i)) :
      prattEarlyCanonicalDyad q=2^i := by
    have hQ : q-1≠0 := by
      have : 0<(2:ℕ)^i := by positivity
      omega
    have ha : i≤(q-1).log2 := (Nat.le_log2 hQ).mpr (by omega)
    have hb : (q-1).log2 < i + 1 := by
      apply (Nat.log2_lt hQ).mpr
      rw [pow_succ,mul_comm]
      omega
    unfold prattEarlyCanonicalDyad
    congr 1
    omega
  refine ⟨c,hc,G,?_,?_⟩
  · have h2 (i : ℕ) : i+1≤(2:ℕ)^i := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ]; omega
    filter_upwards [eventually_ge_atTop Q₁] with i hii
    have hi : Q₁≤(2:ℕ)^i := hii.trans ((Nat.le_succ i).trans (h2 i))
    dsimp only
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (hE (2^i) hi).2.1
    intro q hq
    simp only [Finset.mem_filter] at hq
    obtain ⟨hqI,hqP,hqG⟩ := hq
    obtain ⟨hql,hqu⟩ := Finset.mem_Ioc.mp hqI
    by_cases hm : q∈E (2^i)
    · exact hm
    · exfalso
      apply hqG
      change q.Prime ∧ Q₁≤prattEarlyCanonicalDyad q ∧ q∉E (prattEarlyCanonicalDyad q)
      rw [hAt i q hql hqu]
      exact ⟨hqP,hi,hm⟩
  · intro q hq
    obtain ⟨hqP,hqL,hqE⟩ := hq
    refine ⟨hqP,?_⟩
    intro A hA
    let Q := prattEarlyCanonicalDyad q
    have hQ2 : 2≤Q := (le_max_left _ _).trans hqL
    have hqCan := hCan q hqP
    have hB := (hE Q hqL).2.2 q hqP hqCan.1 hqCan.2 hqE A
      (fun m hm=>⟨(hA m hm).1,(hA m hm).2.1,(hA m hm).2.2.le⟩)
    have hQR : (1:ℝ)<Q := by exact_mod_cast (show 1<Q by omega)
    have hQp := zero_lt_one.trans hQR
    have hQlog := Real.log_pos hQR
    have hqP' : (0:ℝ)<q := by exact_mod_cast hqP.pos
    have hLogU := Real.log_le_log hqP' (by exact_mod_cast hqCan.2 : (q:ℝ)≤2*(Q:ℝ))
    rw [Real.log_mul (by norm_num) hQp.ne'] at hLogU
    have hLog2 : Real.log 2≤Real.log (Q:ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hQ2)
    have H : Real.log (q:ℝ)/2≤Real.log (Q:ℝ) := by linarith only [hLogU,hLog2]
    have hQlog' : 0<Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast hqP.one_lt)
    have hCmp := Real.rpow_le_rpow_of_nonpos (show 0<Real.log (q:ℝ)/2 by positivity) H
      (by norm_num : (-(1/32:ℝ))≤0)
    rw [Real.div_rpow hQlog'.le (by norm_num)] at hCmp
    refine hB.trans (hCmp.trans ?_)
    have H₂ : Real.log (q:ℝ)^(-(1/32:ℝ))/(2:ℝ)^(-(1/32:ℝ))=
      (2:ℝ)^(1/32:ℝ)*Real.log (q:ℝ)^(-(1/32:ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul,mul_comm]
    rw [H₂]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ)≤2) (by norm_num : (1/32:ℝ)≤1)))
      (Real.rpow_nonneg hQlog'.le _)

#print axioms pratt_early_sparse_gate_from_parallel_moment
end
end Pratt
