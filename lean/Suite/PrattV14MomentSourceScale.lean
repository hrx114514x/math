import Suite.PrattV14MomentPatternBudget

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

theorem pratt_floor_half (x : ℝ) (hx : 2≤x) : x/2≤((⌊x⌋₊:ℕ):ℝ) := by
  linarith [Nat.lt_floor_add_one x]

theorem pratt_log_floor_exp_bounds (x : ℝ) (hx : 2≤x) :
    2≤⌊Real.exp x⌋₊ ∧ x/2≤Real.log ((⌊Real.exp x⌋₊:ℕ):ℝ) ∧
      Real.log ((⌊Real.exp x⌋₊:ℕ):ℝ)≤x := by
  have hExp : (2:ℝ)≤Real.exp x := by linarith [Real.add_one_le_exp x]
  have hN : 2≤⌊Real.exp x⌋₊ := (Nat.le_floor_iff (Real.exp_pos x).le).mpr (by exact_mod_cast hExp)
  let r : ℝ := ((⌊Real.exp x⌋₊:ℕ):ℝ)
  have hR : 0<r := by dsimp [r]; exact_mod_cast (by omega : 0<⌊Real.exp x⌋₊)
  have hLog2 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have H := Real.log_le_log (show 0<Real.exp x/2 by positivity) (pratt_floor_half (Real.exp x) hExp)
  rw [Real.log_div (Real.exp_pos x).ne' (by norm_num),Real.log_exp] at H
  have HH := Real.log_le_log hR (Nat.floor_le (Real.exp_pos x).le)
  rw [Real.log_exp] at HH
  exact ⟨hN,by change x/2≤Real.log r; linarith,HH⟩

/-- Choose the actual integer source conductor cutoff and its sieve-band
    endpoint, including all rounding side conditions. -/
theorem pratt_moment_integer_scales (Q C : ℕ) (v H : ℝ)
    (hQ : 0<Q) (hU : 2≤Real.log (Real.log (Q:ℝ)))
    (hv : v≤2*Real.log (Q:ℝ)) (hH : 0<H) (hHmax : H≤Real.log (Q:ℝ)/4)
    (hV : 16128*((C:ℝ)+1)*Real.log (Real.log (Q:ℝ))≤v) :
    let ℓ := Real.log (Q:ℝ)
    let U := Real.log ℓ
    let k := ⌈1000*H/v⌉₊
    let w := 1+Real.log (v/U)
    let L := ⌊ℓ⌋₊
    ∃ Z : ℕ, ∃ z : ℝ,
      2≤Z ∧ Z≤Q ∧ 2≤L ∧ (L:ℝ)≤z ∧
      Real.exp (4*((C:ℝ)+1)*Real.log z)=(Z:ℝ) ∧
      v/4032≤Real.log (Z:ℝ) ∧
      min (ℓ/(8*(k:ℝ))) (v*w^2)/2≤Real.log (Z:ℝ) ∧
      Real.log z=Real.log (Z:ℝ)/(4*((C:ℝ)+1)) ∧
      (4*(k:ℝ))*Real.log (Z:ℝ)≤ℓ/2 ∧
      Real.log (Z:ℝ)≤v*w^2 ∧ (U/2)≤Real.log (L:ℝ) := by
  dsimp only
  let ℓ := Real.log (Q:ℝ)
  let U := Real.log ℓ
  let k := ⌈1000*H/v⌉₊
  let w := 1+Real.log (v/U)
  let a := min (ℓ/(8*(k:ℝ))) (v*w^2)
  let Z := ⌊Real.exp a⌋₊
  let z := Real.exp (Real.log (Z:ℝ)/(4*((C:ℝ)+1)))
  let L := ⌊ℓ⌋₊
  have h₀ : 0<U := by dsimp[U,ℓ]; linarith
  have hU2 : 2≤U := hU
  have hℓ0 : 0<ℓ := by dsimp[ℓ]; linarith
  have hℓ2 : 2≤ℓ := by
    have H := Real.log_le_sub_one_of_pos hℓ0
    linarith
  have hC : 0≤(C:ℝ) := by positivity
  have hv' : 16128*(((C:ℕ):ℝ)+1)*U≤v := hV
  have hVU : U≤v := by nlinarith
  have hv0 : 0<v := h₀.trans_le hVU
  have hbound := pratt_moment_cutoff_bounds ℓ U v H h₀ hVU hv hH hHmax
  change v/2016≤a ∧ a≤ℓ/(8*(k:ℝ)) ∧ _ at hbound
  have ha : 2≤a := by have h := hbound.1; nlinarith
  obtain ⟨hZ2,hZa,hZb⟩ := pratt_log_floor_exp_bounds a ha
  change 2≤Z at hZ2
  change a/2≤Real.log (Z:ℝ) at hZa
  change Real.log (Z:ℝ)≤a at hZb
  have hZ0 : (0:ℝ)<(Z:ℝ) := by exact_mod_cast (by omega : 0<Z)
  have hk0 : 0<k := (pratt_moment_k_bound ℓ v H hv0 hH hHmax).1
  have hk : (1:ℝ)≤(k:ℝ) := by exact_mod_cast hk0
  have hkR : (0:ℝ)<(k:ℝ) := by linarith
  have hal : a≤ℓ := hbound.2.1.trans ((div_le_iff₀ (by positivity : 0<8*(k:ℝ))).mpr (by nlinarith))
  have hZQ : Z≤Q := by
    have H := Real.exp_le_exp.mpr (hZb.trans hal)
    change Real.exp (Real.log (Z:ℝ))≤Real.exp (Real.log (Q:ℝ)) at H
    rw [Real.exp_log hZ0,Real.exp_log (by exact_mod_cast hQ)] at H
    exact_mod_cast H
  have hL2 : 2≤L := (Nat.le_floor_iff hℓ0.le).mpr (by exact_mod_cast hℓ2)
  have hZlo : v/4032≤Real.log (Z:ℝ) := by linarith [hbound.1,hZa]
  have hzL : (L:ℝ)≤z := by
    have H : U≤Real.log (Z:ℝ)/(4*((C:ℝ)+1)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith
    have HH := Real.exp_le_exp.mpr H
    rw [show Real.exp U=ℓ from Real.exp_log hℓ0] at HH
    exact (Nat.floor_le hℓ0.le).trans HH
  have hzScale : Real.exp (4*((C:ℝ)+1)*Real.log z)=(Z:ℝ) := by
    unfold z
    rw [Real.log_exp]
    have H : 4*((C:ℝ)+1)*(Real.log (Z:ℝ)/(4*((C:ℝ)+1)))=Real.log (Z:ℝ) := by
      field_simp [show (C:ℝ)+1≠0 by positivity] <;> ring
    rw [H,Real.exp_log hZ0]
  have hZhi : 4*(k:ℝ)*Real.log (Z:ℝ)≤ℓ/2 := by
    have HH := (le_div_iff₀ (show (0:ℝ)<8*(k:ℝ) by positivity)).mp (hZb.trans hbound.2.1)
    linarith
  have hLLog : U/2≤Real.log (L:ℝ) := by
    have H := Real.log_le_log (show 0<ℓ/2 by positivity) (pratt_floor_half ℓ hℓ2)
    rw [Real.log_div hℓ0.ne' (by norm_num)] at H
    have H2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith
  exact ⟨Z,z,hZ2,hZQ,hL2,hzL,hzScale,hZlo,hZa,Real.log_exp _,hZhi,hZb.trans (min_le_right _ _),hLLog⟩

#print axioms pratt_moment_integer_scales
end
end Pratt
