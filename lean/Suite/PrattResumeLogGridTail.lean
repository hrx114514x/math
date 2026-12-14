import Suite.PrattV14LargeLinksSummable

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 850000

/-- Literal dyadic log tail on any finite set of admitted indices.
    The first possible dyad is rounded down by at most two grid steps. -/
theorem pratt_log_grid_tail (S : Finset ℕ) (a x U : ℝ)
    (ha : 0<a) (hU : 0<U) (hxU : 2*U≤x) (hx : 4*a≤x)
    (hS : ∀ i∈S, x≤((i+1:ℕ):ℝ)*a) :
    (∑ i∈S,1/((((i+1:ℕ):ℝ)*a)*(1+Real.log ((((i+1:ℕ):ℝ)*a)/U))^2)) ≤
      largeLinkLogPotential U (x/2)/a := by
  classical
  let J := ⌊x/a⌋₊
  let b := ((J-1:ℕ):ℝ)*a
  have hx0 : 0≤x := (by positivity : 0≤4*a).trans hx
  have hJ2 : 2≤J := (Nat.le_floor_iff (by positivity)).mpr
    ((le_div_iff₀ ha).mpr (by norm_num; linarith))
  have hJ1 : 1≤J := by omega
  have hbEq : b=((J:ℝ)-1)*a := by unfold b; rw [Nat.cast_sub hJ1,Nat.cast_one]
  have hb : x/2≤b := by
    have H := Nat.lt_floor_add_one (x/a)
    change x/a < (J:ℝ)+1 at H
    have H' := (div_lt_iff₀ ha).mp H
    rw [hbEq]
    nlinarith only [H',hx]
  have hbU : U≤b := (show U≤x/2 by linarith).trans hb
  have hI (i : ℕ) (hi : i∈S) : J-1 ≤ i := by
    have H := (Nat.le_floor_iff (show 0≤x/a by positivity)).mp (show J≤⌊x/a⌋₊ from le_rfl)
    have H' := (le_div_iff₀ ha).mp H
    have H'' : (J:ℝ) ≤ ((i+1:ℕ):ℝ) := by
      apply (mul_le_mul_right ha).mp
      exact H'.trans (hS i hi)
    have hJle : J ≤ i+1 := by exact_mod_cast H''
    omega
  let f (i : ℕ) := i-(J-1)
  have hF : Set.InjOn f (S : Set ℕ) := by
    intro i hi j hj H
    have HI := hI i hi
    have HJ := hI j hj
    change i-(J-1)=j-(J-1) at H
    omega
  let F (i : ℕ) := 1/((b+((i+1:ℕ):ℝ)*a)*(1+Real.log ((b+((i+1:ℕ):ℝ)*a)/U))^2)
  have hFv (i : ℕ) (hi : i∈S) :
      b+((f i+1:ℕ):ℝ)*a=((i+1:ℕ):ℝ)*a := by
    have H := hI i hi
    have HF : (J-1)+(f i+1)=i+1 := by unfold f; omega
    unfold b
    rw [← add_mul,← Nat.cast_add,HF]
  have HS :
      (∑ i∈S,1/((((i+1:ℕ):ℝ)*a)*(1+Real.log ((((i+1:ℕ):ℝ)*a)/U))^2))
        =∑ i∈S.image f,F i := by
    rw [Finset.sum_image hF]
    apply Finset.sum_congr rfl
    intro i hi
    unfold F
    rw [hFv i hi]
  have HB := pratt_log_tail_tsum U b a hU hbU ha
  have hPot : largeLinkLogPotential U b≤largeLinkLogPotential U (x/2) := by
    have hPos : 0<x/2 := by linarith
    have hLog := Real.log_le_log (div_pos hPos hU) (div_le_div_of_nonneg_right hb hU.le)
    have hL : 0<1+Real.log ((x/2)/U) := by
      have Hratio : (1:ℝ)≤(x/2)/U := (le_div_iff₀ hU).mpr (by
        simpa only [one_mul] using (show U≤x/2 by linarith))
      have H := Real.log_nonneg Hratio
      linarith
    unfold largeLinkLogPotential
    exact inv_anti₀ hL (by linarith)
  rw [HS]
  have Hsum := HB.1.sum_le_tsum (S.image f) (fun (i : ℕ) _ => (by unfold F; positivity : 0≤F i))
  exact Hsum.trans (HB.2.trans (div_le_div_of_nonneg_right hPot ha.le))

#print axioms pratt_log_grid_tail
end
end Pratt
