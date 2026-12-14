import Suite.GlueSeedRange

namespace LeanSuite.GlueSeed
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0

private theorem interior_vanishes_or_unit (n : ℕ) (hn : 3 ≤ n) (a : ℂ)
    (x : ℕ → ℂ)
    (f : ∀ i, 0 < i → i < n → a*x i=x (i+1))
    (g : ∀ i, 0 < i → i < n → star a*x i=x (i-1)) :
    (∀ i, i≤n → x i=0) ∨ a*star a=1 := by
  by_cases h1 : x 1 = 0
  · left
    intro i
    induction i with
    | zero => intro _; simpa [h1] using (g 1 (by omega) (by omega)).symm
    | succ i ih =>
      intro hi
      by_cases hzero : i=0
      · simpa [hzero] using h1
      · rw [← f i (by omega) (by omega), ih (by omega), mul_zero]
  · right
    have e : (a*star a)*x 1 = 1*x 1 := by
      rw [one_mul, mul_comm a (star a), mul_assoc, f 1 (by omega) (by omega),
        g 2 (by omega) (by omega)]
    exact mul_right_cancel₀ h1 e

private theorem no_normalized_shift_match (n : ℕ) (hn : 3 ≤ n) (a t r : ℂ)
    (z : Fin (n+1) → ℂ)
    (h : ∀ i, a * z i = ((shift n)ᴴ *ᵥ z) i + uCol n i () * t)
    (h' : ∀ i, star a * z i = (shift n *ᵥ z) i + vCol n i () * r) :
    z = 0 := by
  let x (i : ℕ) : ℂ := if hi : i≤n then z ⟨i, by omega⟩ else 0
  have x_at (i : Fin (n+1)) : x i.val = z i := by
    simp [x, Nat.le_of_lt_succ i.isLt]
  have f (i : ℕ) (hi : 0 < i) (hin : i < n) : a*x i=x (i+1) := by
    let j : Fin n := ⟨i, hin⟩
    have h0 : j.castSucc ≠ 0 := by
      intro e; have ee := congrArg Fin.val e; change i=0 at ee; omega
    have hlast : j.castSucc ≠ Fin.last n := by
      intro e; have ee := congrArg Fin.val e; change i=n at ee; omega
    change a*x j.castSucc.val = x j.succ.val
    rw [x_at j.castSucc, x_at j.succ]
    simpa [adj_shift_mulVec_prev, uCol, h0, hlast] using h j.castSucc
  have g (i : ℕ) (hi : 0 < i) (hin : i < n) : star a*x i=x (i-1) := by
    let j : Fin n := ⟨i-1, by omega⟩
    have h0 : j.succ ≠ 0 := by
      intro e; have ee := congrArg Fin.val e; change i-1+1=0 at ee; omega
    have hlast : j.succ ≠ Fin.last n := by
      intro e; have ee := congrArg Fin.val e; change i-1+1=n at ee; omega
    have ej : j.succ.val = i := by change i-1+1=i; omega
    rw [← ej]
    change star a*x j.succ.val = x j.castSucc.val
    rw [x_at j.succ, x_at j.castSucc]
    simpa [shift_mulVec_succ, vCol, h0, hlast] using h' j.succ
  rcases interior_vanishes_or_unit n hn a x f g with hv | ha
  · funext i
    exact (x_at i).symm.trans (hv i.val (by have := i.isLt; omega))
  · have e10 : a*x 0 = x 1 := by
      rw [← g 1 (by omega) (by omega), ← mul_assoc, ha, one_mul]
    let j0 : Fin n := ⟨0, by omega⟩
    have hfirst := h j0.castSucc
    rw [adj_shift_mulVec_prev] at hfirst
    have efirst : a*x 0 = x 1 + (3/4:ℂ)*t := by
      have ej0 : j0.castSucc = 0 := by apply Fin.ext; rfl
      have e0 : x 0 = z j0.castSucc := x_at j0.castSucc
      have e1 : x 1 = z j0.succ := x_at j0.succ
      rw [e0,e1]
      simp only [uCol,ej0,if_true] at hfirst
      simpa only [ej0] using hfirst
    have ht : t=0 := by
      rw [e10] at efirst
      have he : (3/4:ℂ)*t=0 := by linear_combination -efirst
      exact (mul_eq_zero.mp he).resolve_left (by norm_num)
    have ha0 : a ≠ 0 := by intro e; simp [e] at ha
    have hlast := h (Fin.last n)
    rw [adj_shift_mulVec_last, ht, mul_zero, add_zero] at hlast
    have en : x n = 0 := (x_at (Fin.last n)).trans ((mul_eq_zero.mp hlast).resolve_left ha0)
    have hz (k : ℕ) (hk : k ≤ n) : x (n-k) = 0 := by
      induction k with
      | zero => simpa using en
      | succ k ih =>
        have hi : (n - (k+1))+1 = n-k := by omega
        by_cases he : n-(k+1)=0
        · have h1 : x 1=0 := by
            have h1k : 1 = n-k := by simpa [he] using hi
            rw [h1k]
            exact ih (by omega)
          have hx0 : a*x 0=0 := e10.trans h1
          simpa [he] using (mul_eq_zero.mp hx0).resolve_left ha0
        · have hf := f (n-(k+1)) (by omega) (by omega)
          rw [hi, ih (by omega)] at hf
          exact (mul_eq_zero.mp hf).resolve_left ha0
    funext i
    have hi : n-(n-i.val)=i.val := by have := i.isLt; omega
    have hz' := hz (n-i.val) (by omega)
    rw [hi,x_at] at hz'
    exact hz'

noncomputable def productVec {I : Type*} (a b : ℂ) (z : I → ℂ) : I ⊕ I → ℂ :=
  Sum.elim (a • z) (b • z)

/-- For every original shift seed, the two ranges never contain a nonzero
product vector and its first-factor conjugate simultaneously. -/
theorem shift_seed_no_matched_product (n : ℕ) (hn : 3 ≤ n) (a b : ℂ)
    (z : Fin (n+1) → ℂ)
    (h : productVec a b z ∈ LinearMap.range (seed (shift n) (uCol n)).mulVecLin)
    (h' : productVec (star a) (star b) z ∈
      LinearMap.range (ptFirst (seed (shift n) (uCol n))).mulVecLin) :
    productVec a b z = 0 := by
  have hne : (0 : Fin (n+1)) ≠ Fin.last n := by
    intro e; have ee := congrArg Fin.val e; change 0=n at ee; omega
  rcases (shift_range_first n _).mp h with ⟨t,ht⟩
  rcases (shift_range_transposed n (by omega) _).mp h' with ⟨r,hr⟩
  simp only [productVec, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    Function.comp_def, Sum.elim_inl] at ht hr
  by_cases ha : a=0
  · subst a
    simp only [zero_mul, star_zero] at ht hr
    have hzfun : (fun _ : Fin (n+1) => (0 : ℂ)) = 0 := rfl
    simp only [hzfun, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at ht hr
    by_cases hb : b=0
    · subst b
      funext i; cases i <;> simp [productVec]
    have hbs : star b ≠ 0 := by simpa using hb
    have c (i : Fin (n+1)) : vCol n i () * r = (star b / b) * (uCol n i () * t) := by
      rw [← hr, ← ht]
      field_simp [hb] <;> ring
    have c0 := c 0
    have cn := c (Fin.last n)
    simp [vCol,uCol,hne,hne.symm] at c0 cn
    have hz : (star b / b) * t = 0 := by
      change ((starRingEnd ℂ) b / b) * t = 0
      linear_combination (3:ℂ)/4*c0-(5:ℂ)/4*cn
    have ht0 : t=0 := (mul_eq_zero.mp hz).resolve_left (div_ne_zero hbs hb)
    have zz (i : Fin (n+1)) : b*z i=0 := by simpa [ht0] using ht i
    funext i
    cases i with
    | inl i => simp [productVec]
    | inr i => simpa [productVec] using zz i
  · have has : star a ≠ 0 := by simpa using ha
    have hnorm (i : Fin (n+1)) :
        (b/a)*z i = ((shift n)ᴴ *ᵥ z) i + uCol n i () * (t/a) := by
      have hh := ht i
      rw [show (fun j => a*z j) = a • z by rfl, Matrix.mulVec_smul] at hh
      simp only [Pi.smul_apply,smul_eq_mul] at hh
      field_simp [ha]
      linear_combination hh
    have hnorm' (i : Fin (n+1)) :
        star (b/a)*z i = (shift n *ᵥ z) i + vCol n i () * (r/star a) := by
      have hh := hr i
      rw [show (fun j => star a*z j) = star a • z by rfl, Matrix.mulVec_smul] at hh
      simp only [Pi.smul_apply,smul_eq_mul] at hh
      rw [star_div₀]
      calc
        star b / star a * z i = (star b * z i) / star a := by ring
        _ = _ := by
          rw [hh, add_div]
          have hcan : star a * (shift n *ᵥ z) i / star a = (shift n *ᵥ z) i :=
            (div_eq_iff has).2 (mul_comm _ _)
          rw [hcan]
          ring
    rw [no_normalized_shift_match n hn (b/a) (t/a) (r/star a) z hnorm hnorm']
    funext i; cases i <;> simp [productVec]

#print axioms shift_seed_no_matched_product
end LeanSuite.GlueSeed
