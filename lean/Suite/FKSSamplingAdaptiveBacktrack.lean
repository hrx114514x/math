import Suite.FKSSamplingOracleUpdateCharge
import Suite.SamplingProgress

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {E : Type} [Fintype E]

def samplingAdaptivePotential (y v : E→ℚ) (g : ℚ) : ℚ :=
  ∑ e, (max (y e+g-v e) 0)^2

def samplingAdaptiveSlope (y v a : E→ℚ) (g : ℚ) : ℚ :=
  ∑ e, max (y e+g-v e) 0*(a e-v e)

def samplingAdaptiveTrial (y v a : E→ℚ) (g old s t : ℚ) : Bool :=
  decide (samplingAdaptivePotential y (fun e=>(1-t)*v e+t*a e) g ≤ old-t*s)

/-- Tests the original inequality at the supplied t, then at t/2, etc.
Returns the accepted exponent relative to the starting step and the number
of actual tests. A fuel of B permits B+1 tests including the initial step. -/
def samplingAdaptiveSearch (test : ℚ→Bool) (t : ℚ) : ℕ→Option ℕ × ℕ
  | 0 => if test t then (some 0,1) else (none,1)
  | n+1 =>
    if test t then (some 0,1)
    else let R := samplingAdaptiveSearch test (t/2) n
         (R.1.map Nat.succ,R.2+1)

theorem sampling_adaptive_search_budget (test : ℚ→Bool) (t : ℚ) (B : ℕ) :
    (samplingAdaptiveSearch test t B).2≤B+1 := by
  induction B generalizing t with
  | zero => simp only [samplingAdaptiveSearch]; split <;> omega
  | succ B IH =>
    simp only [samplingAdaptiveSearch]
    split
    · omega
    · dsimp only
      have := IH (t/2)
      omega

theorem sampling_adaptive_search_first (test : ℚ→Bool) (t : ℚ) (B k : ℕ)
    (H : (samplingAdaptiveSearch test t B).1=some k) :
    k≤B ∧ test (t*(1/2:ℚ)^k)=true ∧
      (∀ i<k,test (t*(1/2:ℚ)^i)=false) ∧
      (samplingAdaptiveSearch test t B).2=k+1 := by
  induction B generalizing t k with
  | zero =>
    by_cases T : test t=true
    · simp [samplingAdaptiveSearch,T] at H
      subst k
      simp [samplingAdaptiveSearch,T]
    · simp [samplingAdaptiveSearch,T] at H
  | succ B IH =>
    by_cases T : test t=true
    · simp [samplingAdaptiveSearch,T] at H
      subst k
      simp [samplingAdaptiveSearch,T]
    · simp only [samplingAdaptiveSearch,T,Bool.false_eq_true,if_false] at H ⊢
      cases C : (samplingAdaptiveSearch test (t/2) B).1 with
      | none => simp [C] at H
      | some h =>
        have J : Nat.succ h=k := by
          rw [C] at H
          exact Option.some.inj H
        subst k
        obtain ⟨A,F,G,K⟩ := IH (t/2) h C
        have P (i : ℕ) : t*(1/2:ℚ)^(i+1)=(t/2)*(1/2:ℚ)^i := by rw [pow_succ]; ring
        refine ⟨by omega,by rw [P,F],?_,by omega⟩
        intro i hi
        cases i with
        | zero => simpa using Bool.eq_false_iff.mpr T
        | succ i => rw [P]; exact G i (by omega)

theorem sampling_adaptive_search_complete (test : ℚ→Bool) (t : ℚ) (B k : ℕ)
    (K : k≤B) (T : test (t*(1/2:ℚ)^k)=true) :
    ∃ i≤k,(samplingAdaptiveSearch test t B).1=some i := by
  induction B generalizing t k with
  | zero =>
    have : k=0 := by omega
    subst k
    have T' : test t=true := by simpa using T
    exact ⟨0,by omega,by simp [samplingAdaptiveSearch,T']⟩
  | succ B IH =>
    by_cases F : test t=true
    · exact ⟨0,by omega,by simp [samplingAdaptiveSearch,F]⟩
    · cases k with
      | zero => exact False.elim (F (by simpa using T))
      | succ k =>
        have P : t*(1/2:ℚ)^(k+1)=(t/2)*(1/2:ℚ)^k := by rw [pow_succ]; ring
        obtain ⟨i,I,H⟩ := IH (t/2) k (by omega) (by rwa [P] at T)
        exact ⟨i+1,by omega,by simp [samplingAdaptiveSearch,F,H,Nat.succ_eq_add_one]⟩

def samplingAdaptiveBacktrack (y v a : E→ℚ) (g : ℚ) (B : ℕ) : Option ℕ×ℕ :=
  samplingAdaptiveSearch (samplingAdaptiveTrial y v a g (samplingAdaptivePotential y v g)
    (samplingAdaptiveSlope y v a g)) 1 B

/-- Counts exact rational unit operations and comparisons. The original
potential and slope are cached once; each real retry computes its actual
candidate coordinates and their clipped squared norm. Structural reads
at a supplied coordinate have no rational-operation charge. -/
def samplingAdaptiveBacktrackScalarOps (y v a : E→ℚ) (g : ℚ) (B : ℕ) : ℕ :=
  12*Fintype.card E+(samplingAdaptiveBacktrack y v a g B).2*(9*Fintype.card E+6)

theorem sampling_adaptive_backtrack_scalar_budget (y v a : E→ℚ) (g : ℚ) (B : ℕ) :
    samplingAdaptiveBacktrackScalarOps y v a g B ≤
      12*Fintype.card E+(B+1)*(9*Fintype.card E+6) := by
  unfold samplingAdaptiveBacktrackScalarOps samplingAdaptiveBacktrack
  gcongr
  exact sampling_adaptive_search_budget _ _ _

#print axioms sampling_adaptive_search_first
#print axioms sampling_adaptive_search_complete
#print axioms sampling_adaptive_backtrack_scalar_budget
end FKS


namespace FKS
open scoped BigOperators
variable {E : Type} [Fintype E]
open LeanSuite.SamplingProgress

theorem sampling_adaptive_potential_cast (y v : E→ℚ) (g : ℚ) :
    (samplingAdaptivePotential y v g:ℝ)=
      normSq (deficit (fun i=>(y i:ℝ)) (fun i=>(v i:ℝ)) (g:ℝ)) := by
  unfold samplingAdaptivePotential normSq deficit
  push_cast
  rfl

theorem sampling_adaptive_slope_cast (y v a : E→ℚ) (g : ℚ) :
    (samplingAdaptiveSlope y v a g:ℝ)=
      ∑ e,deficit (fun i=>(y i:ℝ)) (fun i=>(v i:ℝ)) (g:ℝ) e*((a e:ℝ)-(v e:ℝ)) := by
  unfold samplingAdaptiveSlope deficit
  push_cast
  rfl

theorem sampling_adaptive_small_step_accepted (y v a : E→ℚ) (g t : ℚ)
    (n : ℕ) (hn : 0<n) (hN : Fintype.card E≤n)
    (hv : ∀ e,0≤v e ∧ v e≤1) (ha : ∀ e,0≤a e ∧ a e≤1)
    (ht : 0≤t) (high : t≤samplingAdaptiveSlope y v a g/(n:ℚ)) :
    samplingAdaptiveTrial y v a g (samplingAdaptivePotential y v g)
      (samplingAdaptiveSlope y v a g) t=true := by
  let s := samplingAdaptiveSlope y v a g
  let Y (e : E) : ℝ := y e
  let V (e : E) : ℝ := v e
  let A (e : E) : ℝ := a e
  have HV : ∀ e,0≤V e ∧ V e≤1 := fun e=>⟨by dsimp [V]; exact_mod_cast (hv e).1,by dsimp [V]; exact_mod_cast (hv e).2⟩
  have HA : ∀ e,0≤A e ∧ A e≤1 := fun e=>⟨by dsimp [A]; exact_mod_cast (ha e).1,by dsimp [A]; exact_mod_cast (ha e).2⟩
  have HN : (Fintype.card E:ℝ)≤(n:ℝ) := by exact_mod_cast hN
  have hT : 0≤(t:ℝ) := by exact_mod_cast ht
  have nt : (t:ℝ)*(n:ℝ)≤(s:ℝ) := by
    have H := (le_div_iff₀ (show 0<(n:ℚ) by exact_mod_cast hn)).mp high
    exact_mod_cast H
  have Hs : (s:ℝ)*1≤∑ e,deficit Y V (g:ℝ) e*(A e-V e) := by
    rw [mul_one]
    exact (sampling_adaptive_slope_cast y v a g).le
  have step := update_decreases Y V A (g:ℝ) (t:ℝ) (s:ℝ) 1 (n:ℝ) HV HA hT HN Hs
  have debit := mul_le_mul_of_nonneg_left nt hT
  have final : normSq (deficit Y (mix V A (t:ℝ)) (g:ℝ)) ≤
      normSq (deficit Y V (g:ℝ))-(t:ℝ)*(s:ℝ) := by nlinarith only [step,debit]
  apply decide_eq_true_eq.mpr
  have Hf : (samplingAdaptivePotential y (fun e=>(1-t)*v e+t*a e) g:ℝ)≤
      ((samplingAdaptivePotential y v g-t*s:ℚ):ℝ) := by
    rw [Rat.cast_sub,Rat.cast_mul,sampling_adaptive_potential_cast,sampling_adaptive_potential_cast]
    have E : (fun i=>(↑((1-t)*v i+t*a i):ℝ))=mix V A (t:ℝ) := by
      funext e
      simp [mix,V,A]
    rw [E]
    exact final
  exact_mod_cast Hf

#print axioms sampling_adaptive_small_step_accepted
end FKS


namespace FKS
open scoped BigOperators
variable {E : Type} [Fintype E]

theorem sampling_adaptive_backtrack_accepted (y v a : E→ℚ) (g : ℚ)
    (n : ℕ) (hn : 0<n) (hN : Fintype.card E≤n)
    (hv : ∀ e,0≤v e ∧ v e≤1) (ha : ∀ e,0≤a e ∧ a e≤1)
    (B : ℕ) (HB : (1/2:ℚ)^B≤samplingAdaptiveSlope y v a g/(n:ℚ)) :
    ∃ k≤B, let s := samplingAdaptiveSlope y v a g
      let t := (1/2:ℚ)^k
      (samplingAdaptiveBacktrack y v a g B).1=some k ∧
      (samplingAdaptiveBacktrack y v a g B).2=k+1 ∧
      min 1 (s/(2*(n:ℚ)))≤t ∧ t≤1 ∧
      samplingAdaptivePotential y (fun e=>(1-t)*v e+t*a e) g≤samplingAdaptivePotential y v g-t*s := by
  let test := samplingAdaptiveTrial y v a g (samplingAdaptivePotential y v g) (samplingAdaptiveSlope y v a g)
  have C : ∀ θ : ℚ, 0≤θ → θ≤samplingAdaptiveSlope y v a g/(n:ℚ) → test θ=true :=
    fun θ => sampling_adaptive_small_step_accepted y v a g θ n hn hN hv ha
  obtain ⟨k,K,F⟩ := sampling_adaptive_search_complete test 1 B B le_rfl
    (by simpa using C ((1/2:ℚ)^B) (by positivity) HB)
  obtain ⟨_,G,R,W⟩ := sampling_adaptive_search_first test 1 B k F
  simp only [one_mul] at G R
  refine ⟨k,K,F,W,?_,pow_le_one₀ (by norm_num) (by norm_num),of_decide_eq_true G⟩
  cases k with
  | zero =>
    simp only [pow_zero]
    exact min_le_left _ _
  | succ k =>
    have L : ¬ (1/2:ℚ)^k≤samplingAdaptiveSlope y v a g/(n:ℚ) := by
      intro T
      have Q := C _ (by positivity) T
      rw [R k (by omega)] at Q
      contradiction
    calc
      _ ≤ samplingAdaptiveSlope y v a g/(2*(n:ℚ)) := min_le_right _ _
      _ ≤ (1/2:ℚ)^(k+1) := by
        have N : (n:ℚ)≠0 := by exact_mod_cast hn.ne'
        have J := mul_le_mul_of_nonneg_right (lt_of_not_ge L).le (show 0≤(1/2:ℚ) by norm_num)
        rw [pow_succ]
        calc
          samplingAdaptiveSlope y v a g/(2*(n:ℚ)) =
            (samplingAdaptiveSlope y v a g/(n:ℚ))*(1/2:ℚ) := by
              field_simp [N] <;> ring_nf <;> simp
          _ ≤ _ := J

#print axioms sampling_adaptive_backtrack_accepted
end FKS

