import Suite.PPTV23UniformExcursionCount
import Suite.PPTV23UniformizationFactors
import Suite.PPTV23PoissonMoments
import Mathlib.Analysis.SpecificLimits.Normed

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section

def uniformExcursionRatio (n k s : ℕ) (a b : ℝ) : ℝ :=
    (a^k*b^s) * (Fintype.card (uniformExcursionSchedule n k s):ℝ) *
    (n.factorial:ℝ) / ((n+2*k+s).factorial:ℝ)

theorem uniformExcursionRatio_nonneg (n k s : ℕ) (a b : ℝ) (a0 : 0≤a) (b0 : 0≤b) :
    0≤uniformExcursionRatio n k s a b := by
  unfold uniformExcursionRatio
  positivity

theorem uniformExcursionRatio_le (n k s : ℕ) (hn : 0<n) (a b : ℝ) (a0 : 0≤a) (b0 : 0≤b) :
    uniformExcursionRatio n k s a b ≤
       (((a/(n:ℝ))^k)/(k.factorial:ℝ)) * ((Nat.multichoose k s:ℕ):ℝ) * (b/(n:ℝ))^s := by
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have d0 : 0<((n+2*k+s).factorial:ℝ) := by positivity
  have f0 : 0<(k.factorial:ℝ) := by positivity
  have e : ((n+k).choose k:ℝ)*(n.factorial:ℝ)*(k.factorial:ℝ)*(n:ℝ)^(k+s) ≤
      ((n+2*k+s).factorial:ℝ) := by exact_mod_cast clock_interleaving_factorial_bound n k s
  have f : ((n+k).choose k:ℝ)*(n.factorial:ℝ) / ((n+2*k+s).factorial:ℝ) ≤
      1 / ((k.factorial:ℝ)*(n:ℝ)^(k+s)) := by
    apply (div_le_div_iff₀ d0 (mul_pos f0 (pow_pos nn _))).mpr
    convert e using 1 <;> ring
  have z := mul_le_mul_of_nonneg_left f
    (show 0≤(a^k*b^s)*((Nat.multichoose k s:ℕ):ℝ) by positivity)
  unfold uniformExcursionRatio
  rw [uniform_excursion_schedule_count]
  push_cast
  calc
    _ = (a^k*b^s)*((Nat.multichoose k s:ℕ):ℝ)*
      (((n+k).choose k:ℝ)*(n.factorial:ℝ) / ((n+2*k+s).factorial:ℝ)) := by ring
    _ ≤ _ := z
    _ = _ := by
      rw [div_pow,div_pow,pow_add]
      field_simp
      ring

theorem multichoose_geometric_HasSum (k : ℕ) (hk : 0<k) (x : ℝ) (x0 : 0≤x) (x1 : x<1) :
    HasSum (fun s : ℕ => (Nat.multichoose k s:ℝ)*x^s) (1/(1-x)^k) := by
  cases k with
  | zero => omega
  | succ k =>
    have h := hasSum_choose_mul_geometric_of_norm_lt_one k (r:=x) (by simpa [Real.norm_eq_abs,abs_of_nonneg x0] using x1)
    convert h using 1
    funext s
    have e : Nat.multichoose (k+1) s = (s+k).choose k := by
      rw [Nat.multichoose_eq,show k+1+s-1=s+k by omega]
      exact Nat.choose_symm_add
    rw [e]

theorem uniformExcursionRatio_sum_le (n k : ℕ) (nn : 0<n) (kk : 0<k)
    (a b : ℝ) (a0 : 0≤a) (b0 : 0≤b) (bn : b<(n:ℝ)) :
    Summable (fun s => uniformExcursionRatio n k s a b) ∧
      (∑' s,uniformExcursionRatio n k s a b) ≤ (a/((n:ℝ)-b))^k/(k.factorial:ℝ) := by
  have n0 : 0<(n:ℝ) := by exact_mod_cast nn
  let x := b/(n:ℝ)
  let u := (a/(n:ℝ))^k/(k.factorial:ℝ)
  have x0 : 0≤x := div_nonneg b0 n0.le
  have x1 : x<1 := (div_lt_one n0).mpr bn
  have h := (multichoose_geometric_HasSum k kk x x0 x1).mul_left u
  have bp s := uniformExcursionRatio_le n k s nn a b a0 b0
  have db (s : ℕ) : uniformExcursionRatio n k s a b ≤ u*((Nat.multichoose k s:ℝ)*x^s) := by
    simpa [x,u,mul_assoc] using bp s
  have sm : Summable (fun s => uniformExcursionRatio n k s a b) :=
    Summable.of_nonneg_of_le (fun s => uniformExcursionRatio_nonneg n k s a b a0 b0) db h.summable
  refine ⟨sm,?_⟩
  calc
    _ ≤ ∑' s,u*((Nat.multichoose k s:ℝ)*x^s) := sm.tsum_le_tsum db h.summable
    _ = u*(1/(1-x)^k) := h.tsum_eq
    _ = _ := by
      have ee : (a/(n:ℝ))/(1-x)=a/((n:ℝ)-b) := by
        dsimp [x]
        field_simp
      dsimp [u]
      calc
        _ = ((a/(n:ℝ))^k/(1-x)^k)/(k.factorial:ℝ) := by ring
        _ = _ := by rw [←div_pow,ee]


#print axioms uniformExcursionRatio_sum_le
end
end LeanSuite.PPTSlot
