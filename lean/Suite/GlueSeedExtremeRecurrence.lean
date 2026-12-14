import Suite.GlueSeedEdge

namespace LeanSuite.GlueSeed
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0

noncomputable def edgeU (n i : ℕ) : ℂ := if i = 0 then 3/4 else if i = n then 5/4 else 0
noncomputable def edgeV (n i : ℕ) : ℂ := if i = 0 then 5/4 else if i = n then 3/4 else 0

/-- Direct proof of the rigidity behind the shifted PPT blocks. The equations
are the upper and lower range conditions in the two orientations. -/
theorem shift_extreme_first_blocks (n : ℕ) (hn : 3 ≤ n) (A B : ℕ → ℕ → ℂ)
    (p q : ℕ → ℂ)
    (ha : ∀ i j, i ≤ n → j ≤ n → star (A j i) = A i j)
    (hL : ∀ i j, i ≤ n → j ≤ n →
      B i j = (if i < n then A (i+1) j else 0) + edgeU n i * p j)
    (hR : ∀ i j, i ≤ n → j ≤ n →
      B i j = (if 0 < j then A i (j-1) else 0) + edgeV n j * q i)
    (hC : ∀ i j, 0 < i → i < n → j ≤ n → star (B j (i+1)) = B (i-1) j) :
    (∀ i j, i ≤ n → j ≤ n → A i j = if i=j then A 0 0 else 0) ∧
    (∀ j, j ≤ n → p j=0) := by
  have LN (i j : ℕ) (hi : 0 < i) (hin : i < n) (hj : j ≤ n) :
      B i j = A (i+1) j := by
    simpa [edgeU,hi.ne',hin.ne,hin] using hL i j (by omega) hj
  have RN (i j : ℕ) (hi : i ≤ n) (hj : 0 < j) (hjn : j < n) :
      B i j = A i (j-1) := by
    simpa [edgeV,hj.ne',hjn.ne,hj] using hR i j hi (by omega)
  have Step (i j : ℕ) (hi : 0 < i) (hin : i < n) (hj : 0 < j) (hjn : j < n) :
      A (i+1) j = A i (j-1) :=
    (LN i j hi hin (by omega)).symm.trans (RN i j (by omega) hj hjn)
  have Low (d k : ℕ) (hd : 0 < d) (hk : d+k ≤ n) : A (d+k) k = A d 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := Step (d+k) (k+1) (by omega) (by omega) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hs
      exact hs.trans (ih (by omega))
  have Dtwo (i : ℕ) (hi : 0 < i) (hin : i < n) :
      A (i+1) (i+1) = A (i-1) (i-1) := by
    have hh := hC i i hi hin (by omega)
    rw [LN i (i+1) hi hin (by omega), RN (i-1) i (by omega) hi hin,
      ha (i+1) (i+1) (by omega) (by omega)] at hh
    exact hh
  have Dina (k : ℕ) (hk : k+1 < n) : A (k+1) (k+1)=A 1 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hs := Step (k+1) (k+1+1) (by omega) (by omega) (by omega) hk
      rw [Nat.add_sub_cancel] at hs
      exact hs.trans (ih (by omega))
  have D10 : A 1 1 = A 0 0 := (Dina 1 (by omega)).symm.trans (Dtwo 1 (by omega) (by omega))
  have Diag (i : ℕ) (hi : i ≤ n) : A i i = A 0 0 := by
    by_cases hiz : i=0
    · simp [hiz]
    by_cases hin : i<n
    · have eq : i-1+1=i := by omega
      have hh := Dina (i-1) (by omega)
      rwa [eq, D10] at hh
    · have ee : i=n := by omega
      subst i
      have hh := Dtwo (n-1) (by omega) (by omega)
      have e1 : n-1+1=n := by omega
      rw [e1] at hh
      have hh' := Dina (n-1-1-1) (by omega)
      have e2 : n-1-1-1+1=n-1-1 := by omega
      rw [e2, D10] at hh'
      exact hh.trans hh'
  have Root (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) : A 1 j = A 0 (j-1) := by
    by_cases hj1 : j=1
    · subst j; simpa using D10
    have ej : j-1+1=j := by omega
    have hl := Low (j-1) 1 (by omega) (by omega)
    rw [ej] at hl
    rw [← ha 1 j (by omega) hjn, ← ha 0 (j-1) (by omega) (by omega), hl]
  have L0 (j : ℕ) (hj : j ≤ n) : B 0 j = A 1 j + (3/4:ℂ)*p j := by
    simpa [edgeU, show 0<n by omega] using hL 0 j (by omega) hj
  have Ln (j : ℕ) (hj : j ≤ n) : B n j = (5/4:ℂ)*p j := by
    simpa [edgeU, show n≠0 by omega] using hL n j (by omega) hj
  have R0 (i : ℕ) (hi : i ≤ n) : B i 0 = (5/4:ℂ)*q i := by
    simpa [edgeV] using hR i 0 hi (by omega)
  have Rn (i : ℕ) (hi : i ≤ n) : B i n = A i (n-1) + (3/4:ℂ)*q i := by
    simpa [edgeV, show 0<n by omega,show n≠0 by omega] using hR i n hi (by omega)
  have pMid (j : ℕ) (hj : 0 < j) (hjn : j < n) : p j=0 := by
    have hh := (L0 j (by omega)).symm.trans (RN 0 j (by omega) hj hjn)
    rw [Root j hj (by omega)] at hh
    have hz : (3/4:ℂ)*p j=0 := add_eq_left.mp hh
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have LowZero (d : ℕ) (hd : 2 ≤ d) (hdn : d ≤ n) : A d 0=0 := by
    let j := n-d+1
    have hj : 0 < j := by dsimp [j]; omega
    have hjn : j < n := by dsimp [j]; omega
    have hx := (RN n j (by omega) hj hjn).symm.trans (Ln j (by omega))
    rw [pMid j hj hjn, mul_zero] at hx
    have hdj : d+(j-1)=n := by dsimp [j]; omega
    have hlow := Low d (j-1) (by omega) (by omega)
    rw [hdj] at hlow
    exact hlow.symm.trans hx
  have p0 : p 0 = 0 := by
    have hh := hC 1 0 (by omega) (by omega) (by omega)
    rw [RN 0 2 (by omega) (by omega) (by omega), L0 0 (by omega)] at hh
    change star (A 0 1) = A 1 0 + (3/4:ℂ)*p 0 at hh
    rw [ha 1 0 (by omega) (by omega)] at hh
    have hz : (3/4:ℂ)*p 0=0 := add_eq_left.mp hh.symm
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have pm : p n = 0 := by
    have hh := hC 1 n (by omega) (by omega) (by omega)
    rw [Ln 2 (by omega),pMid 2 (by omega) (by omega),mul_zero,star_zero,L0 n (by omega)] at hh
    change 0 = A 1 n + (3/4:ℂ)*p n at hh
    have hd : (n-1)+1=n := by omega
    have he := Low (n-1) 1 (by omega) (by omega)
    rw [hd, LowZero (n-1) (by omega) (by omega)] at he
    rw [← ha 1 n (by omega) (by omega),he,star_zero,zero_add] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (by norm_num)
  have a1 : A 1 0=0 := by
    have h0 := (R0 n (by omega)).symm.trans (Ln 0 (by omega))
    rw [p0,mul_zero] at h0
    have hq : q n=0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
    have hm := (Rn n (by omega)).symm.trans (Ln n (by omega))
    rw [pm,hq,mul_zero,mul_zero,add_zero] at hm
    have hlow := Low 1 (n-1) (by omega) (by omega)
    have he : 1+(n-1)=n := by omega
    rwa [he,hm,eq_comm] at hlow
  have allLower (i j : ℕ) (hi : i ≤ n) (hj : j < i) : A i j=0 := by
    let d := i-j
    have hd : 0 < d := by dsimp [d]; omega
    have he : d+j=i := by dsimp [d]; omega
    have hh := Low d j hd (by omega)
    rw [he] at hh
    by_cases ed : d=1
    · rwa [ed,a1] at hh
    · rwa [LowZero d (by omega) (by omega)] at hh
  refine ⟨?_,?_⟩
  · intro i j hi hj
    by_cases h : i=j
    · subst j; simpa using Diag i hi
    rw [if_neg h]
    by_cases hji : j < i
    · exact allLower i j hi hji
    · rw [← ha i j hi hj,allLower j i hj (by omega),star_zero]
  · intro j hj
    by_cases h0 : j=0
    · simpa [h0] using p0
    by_cases hm : j=n
    · simpa [hm] using pm
    exact pMid j (by omega) (by omega)

#print axioms shift_extreme_first_blocks
end LeanSuite.GlueSeed
