import Suite.PrattV14DyadicPrimeMass

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

theorem prime_mass_power_window (S : Finset ℕ) (J L : ℕ) (hJ : 0<J)
    (hS : ∀ p∈S,p.Prime ∧ 2^J<p ∧ p≤2^(J+L)) :
    (∑ p∈S,(p:ℝ)⁻¹) ≤ 2*(L:ℝ)/(J:ℝ) := by
  classical
  let f (p : ℕ) := (p-1).log2
  let I := Finset.Ico J (J+L)
  let B (j : ℕ) := S.filter (fun p=>f p=j)
  have Hunion : I.biUnion B=S := by
    ext p
    simp only [Finset.mem_biUnion,B,Finset.mem_filter]
    constructor
    · rintro ⟨j,_,hp,_⟩
      exact hp
    · intro hp
      have H := hS p hp
      have hp0 : p-1≠0 := by have := H.1.two_le; omega
      refine ⟨f p, Finset.mem_Ico.mpr ⟨(Nat.le_log2 hp0).mpr ?_,
        (Nat.log2_lt hp0).mpr ?_⟩,hp,rfl⟩
      · have h := H.2.1
        omega
      · have h := H.2.2
        omega
  have hdis : Set.PairwiseDisjoint (↑I : Set ℕ) B := by
    intro j hj k hk hjk
    apply Finset.disjoint_left.mpr
    intro p hp hpk
    exact hjk ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hpk).2)
  rw [← Hunion,Finset.sum_biUnion hdis]
  have HE (j : ℕ) (hj : j∈I) : (∑ p∈B j,(p:ℝ)⁻¹)≤2/(J:ℝ) := by
    have hJj : J≤j := (Finset.mem_Ico.mp hj).1
    have hj0 : 0<j := hJ.trans_le hJj
    have hpow : 2≤2^j := by
      simpa using Nat.pow_le_pow_right Nat.zero_lt_two (show 1≤j from hj0)
    have H := prime_dyad_reciprocal_mass (B j) (2^j) hpow (fun p hp=>by
      have h := Finset.mem_filter.mp hp
      have hpr := (hS p h.1).1
      have hp0 : p-1≠0 := by have := hpr.two_le; omega
      have h1 := Nat.log2_self_le hp0
      have h2 := Nat.lt_log2_self (n:=p-1)
      have hh : (p-1).log2=j := h.2
      rw [hh] at h1 h2
      rw [pow_succ,mul_comm] at h2
      exact ⟨hpr,by omega,by omega⟩)
    have hlog := Real.log_pos (show (1:ℝ)<2 by norm_num)
    have hpj : (0:ℝ)<(j:ℝ) := by exact_mod_cast hj0
    have he : 2*Real.log 2 / Real.log ((2^j:ℕ):ℝ)=2/(j:ℝ) := by
      rw [Nat.cast_pow,Real.log_pow]
      push_cast
      field_simp [hlog.ne',hpj.ne'] <;> ring
    rw [he] at H
    exact H.trans (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hJ)
      (by exact_mod_cast hJj))
  calc
    _ ≤ ∑ _j∈I,2/(J:ℝ) := Finset.sum_le_sum HE
    _ = _ := by simp [I,nsmul_eq_mul,Nat.card_Ico]; ring

/-- A full square-root geometric sieve band has a universal reciprocal
    prime-mass bound. This is the elementary replacement for the
    manuscript's invoked Mertens estimate in this particular step. -/
theorem prime_mass_geometricBand (S : Finset ℕ) (A : ℝ) (hA : 2≤A)
    (hS : ∀ p∈S,p.Prime ∧ A<(p:ℝ) ∧ (p:ℝ)≤A^2) :
    (∑ p∈S,(p:ℝ)⁻¹) ≤ 6 := by
  let N := ⌊A⌋₊
  let J := N.log2
  have hA0 : 0≤A := by linarith
  have hN : 2≤N := (Nat.le_floor_iff hA0).mpr (by exact_mod_cast hA)
  have hN0 : N≠0 := by omega
  have hJ : 0<J := (Nat.le_log2 hN0).mpr (by simpa using hN)
  have hNL : 2^J≤N := Nat.log2_self_le hN0
  have hNU : N<2^(J+1) := Nat.lt_log2_self
  have hAn : (N:ℝ)≤A := Nat.floor_le hA0
  have hAn' : A<(N:ℝ)+1 := Nat.lt_floor_add_one A
  have hAP : A<((2^(J+1):ℕ):ℝ) := hAn'.trans_le (by exact_mod_cast hNU)
  have H := prime_mass_power_window S J (J+2) hJ (fun p hp=>by
    obtain ⟨hP,hL,hR⟩ := hS p hp
    refine ⟨hP,?_⟩
    constructor
    · have hcast : ((2^J:ℕ):ℝ) < (p:ℝ) :=
        (show ((2^J:ℕ):ℝ)≤(N:ℝ) by exact_mod_cast hNL).trans_lt (hAn.trans_lt hL)
      exact_mod_cast hcast
    · have hPow : A^2 ≤ (((2^(J+1):ℕ):ℝ))^2 :=
        pow_le_pow_left₀ hA0 hAP.le _
      have he : ((2^(J+1):ℕ):ℝ)^2 = ((2^(J+(J+2)):ℕ):ℝ) := by
        rw [← Nat.cast_pow,← pow_mul]
        congr 2
        omega
      rw [he] at hPow
      exact_mod_cast hR.trans hPow)
  apply H.trans
  apply (div_le_iff₀ (by exact_mod_cast hJ : (0:ℝ)<(J:ℝ))).mpr
  push_cast
  have hJ1 : (1:ℝ)≤(J:ℝ) := by exact_mod_cast hJ
  linarith

#print axioms prime_mass_power_window
#print axioms prime_mass_geometricBand
end
end Pratt
