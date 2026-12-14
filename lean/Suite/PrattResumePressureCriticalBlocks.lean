import Suite.PrattResumePressureExactHeightWords
import Suite.PrattResumePressureGrowingReciprocal
import Suite.PrattResumePressureActualCutCrossing

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1700000

/-- A total logarithmic growth budget forces one complete block to
have small log-log growth, with no probabilistic assumptions. -/
theorem pratt_finite_loglog_block {N : ℕ} (hN : 0<N) (L : ℕ→ℝ)
    (g : ℝ) (h : L N-L 0≤(N:ℝ)*g) :
    ∃ i<N,L (i+1)-L i≤g := by
  classical
  by_contra! H
  have E : ∀ n : ℕ, (∑ i∈Finset.range n,(L (i+1)-L i))=L n-L 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  have B : (∑ _i∈Finset.range N,g)< ∑ i∈Finset.range N,(L (i+1)-L i) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hN.ne')
      (fun i hi=>H i (Finset.mem_range.mp hi))
  rw [E] at B
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at B
  exact (not_lt_of_ge h) B

theorem pratt_actual_word_middle {q : ℕ} {w : List ℕ} (W : cutoffPrimeWord 2 q w)
    {i j : ℕ} (hij : i+j≤w.length) :
    let s := readPrimePath q (w.take i)
    let v := (w.drop i).take j
    cutoffPrimeWord 2 s v ∧ v.length=j ∧
      readPrimePath s v=readPrimePath q (w.take (i+j)) ∧ i≤height s := by
  dsimp
  have hi : i≤w.length := by omega
  have hj : j≤(w.drop i).length := by simp only [List.length_drop]; omega
  refine ⟨cutoffPrimeWord_prefix (cutoffPrimeWord_suffix W i hi) j hj,
    List.length_take_of_le hj,?_,(pratt_exact_word_cut W i hi).2.2.2⟩
  rw [List.take_add,readPrimePath_append]

/-- The small-increase segment extracted from an actual unrestricted
prime-chain witness. Its index is one of the disjoint length-j
blocks in the prescribed final window; both endpoints are actual
primes and its starting vertex retains its exact prefix height. -/
theorem pratt_actual_short_log_growth_segment {q : ℕ} {w : List ℕ}
    (W : cutoffPrimeWord 2 q w) (k j N : ℕ) (hN : 0<N)
    (hfit : k+N*j≤w.length) (g : ℝ)
    (hbudget :
      Real.log (Real.log (readPrimePath q (w.take (k+N*j)):ℝ)) -
      Real.log (Real.log (readPrimePath q (w.take k):ℝ)) ≤ (N:ℝ)*g) :
    ∃ i<N, ∃ s r : ℕ, ∃ v : List ℕ,
      s=readPrimePath q (w.take (k+i*j)) ∧
      r=readPrimePath q (w.take (k+(i+1)*j)) ∧
      cutoffPrimeWord 2 s v ∧ v.length=j ∧ readPrimePath s v=r ∧
      k+i*j≤height s ∧ s.Prime ∧ r.Prime ∧
      Real.log (r:ℝ)≤Real.exp g*Real.log (s:ℝ) := by
  let L (i : ℕ) := Real.log (Real.log (readPrimePath q (w.take (k+i*j)):ℝ))
  have E : L N-L 0≤(N:ℝ)*g := by simpa [L] using hbudget
  obtain ⟨i,hi,HG⟩ := pratt_finite_loglog_block hN L g E
  have hI : k+(i+1)*j≤w.length :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right j (by omega : i+1≤N)) k).trans hfit
  have Eq : k+i*j+j=k+(i+1)*j := by ring
  have mid := pratt_actual_word_middle W (show k+i*j+j≤w.length by rwa [Eq])
  dsimp only at mid
  rw [Eq] at mid
  let s := readPrimePath q (w.take (k+i*j))
  let r := readPrimePath q (w.take (k+(i+1)*j))
  have sP : s.Prime := (W.2 _ (by omega)).2
  have rP : r.Prime := (W.2 _ hI).2
  have hs : 0<Real.log (s:ℝ) := Real.log_pos (by exact_mod_cast sP.one_lt)
  have hr : 0<Real.log (r:ℝ) := Real.log_pos (by exact_mod_cast rP.one_lt)
  refine ⟨i,hi,s,r,(w.drop (k+i*j)).take j,rfl,rfl,
    mid.1,mid.2.1,mid.2.2.1,mid.2.2.2,sP,rP,?_⟩
  have H : Real.log (Real.log (r:ℝ)) ≤ g+Real.log (Real.log (s:ℝ)) := by
    change Real.log (Real.log (r:ℝ))-Real.log (Real.log (s:ℝ))≤g at HG
    linarith only [HG]
  have B := Real.exp_le_exp.mpr H
  rwa [Real.exp_add,Real.exp_log hr,Real.exp_log hs] at B

/-- Dyadic rankin admissibility for the original 3/2 log-growth
segment, with the exact product of its genuine integer multipliers. -/
theorem pratt_log_growth_segment_prod_dyadic {Q s r : ℕ} {v : List ℕ}
    (hQ : 2≤Q) (hQs : Q<s) (hsQ : s≤2*Q) (hr : readPrimePath s v=r)
    (hg : Real.log (r:ℝ)≤(3/2:ℝ)*Real.log (s:ℝ)) :
    v.prod≤Q^2 := by
  have hs : 0<(s:ℝ) := by exact_mod_cast (by omega : 0<s)
  have H (a : ℕ) (w : List ℕ) (ha : 0<a) : 0<readPrimePath a w := by
    induction w generalizing a with
    | nil => simpa [readPrimePath] using ha
    | cons m w ih =>
      change 0<readPrimePath (m*a+1) w
      exact ih (m*a+1) (Nat.succ_pos _)
  have rpos : 0<(r:ℝ) := by
    have E := H s v (by exact_mod_cast hs)
    rw [hr] at E
    exact_mod_cast E
  have h := Real.exp_le_exp.mpr hg
  rw [Real.exp_log rpos, mul_comm (3/2:ℝ),←Real.rpow_def_of_pos hs] at h
  have hP : (s:ℝ)*(v.prod:ℝ)≤(r:ℝ) := by
    exact_mod_cast (hr ▸ pratt_prime_word_prod_lower s v)
  have hb : (s:ℝ)^(1/2:ℝ) ≤ (Q:ℝ) := by
    have M : (s:ℝ)≤(Q:ℝ)^2 := by
      have hQ' : (2:ℝ)≤Q := by exact_mod_cast hQ
      have A : (s:ℝ)≤2*(Q:ℝ) := by exact_mod_cast hsQ
      nlinarith only [A,mul_nonneg (sub_nonneg.mpr hQ') (show 0≤(Q:ℝ) by positivity)]
    rw [←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,M⟩
  have hMul : (s:ℝ)^(3/2:ℝ)=(s:ℝ)*(s:ℝ)^(1/2:ℝ) := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hs,Real.rpow_one]
  have C : (v.prod:ℝ)≤(Q:ℝ) := (le_of_mul_le_mul_left ((hP.trans (h.trans_eq hMul)).trans
      (mul_le_mul_of_nonneg_left hb hs.le)) hs)
  have D : v.prod≤Q := by exact_mod_cast C
  exact D.trans (by nlinarith)

#print axioms pratt_actual_short_log_growth_segment
#print axioms pratt_log_growth_segment_prod_dyadic
end
end Pratt
