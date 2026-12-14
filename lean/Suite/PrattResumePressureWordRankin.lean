import Suite.PrattResumeRankinHarmonic
import Suite.PrattResumePressureExplicitInputs

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2400000

/-- All ordered finite positive multiplier words from a finite alphabet. -/
def prattFixedWords (T : Finset ℕ) : ℕ→Finset (List ℕ)
  | 0 => {[]}
  | k+1 => T.biUnion (fun a=>(prattFixedWords T k).image (List.cons a))

theorem pratt_fixed_words_mem (T : Finset ℕ) (w : List ℕ)
    (h : ∀ a∈w,a∈T) : w∈prattFixedWords T w.length := by
  induction w with
  | nil => simp [prattFixedWords]
  | cons a w ih =>
    exact Finset.mem_biUnion.mpr ⟨a,h a List.mem_cons_self,
      Finset.mem_image.mpr ⟨w,ih (fun b hb=>h b (List.mem_cons_of_mem _ hb)),rfl⟩⟩

theorem pratt_fixed_words_product_sum (T : Finset ℕ) (g : ℕ→ℝ) (k : ℕ) :
    (∑ w∈prattFixedWords T k,(w.map g).prod)=(∑ a∈T,g a)^k := by
  classical
  induction k with
  | zero => simp [prattFixedWords]
  | succ k ih =>
    rw [prattFixedWords,Finset.sum_biUnion]
    · have H (a : ℕ) (_ : a∈T) :
        (∑ w∈(prattFixedWords T k).image (List.cons a),(w.map g).prod)=
          g a*(∑ w∈prattFixedWords T k,(w.map g).prod) := by
        rw [Finset.sum_image (fun x _ y _ h=> (List.cons.inj h).2),Finset.mul_sum]
        simp only [List.map_cons,List.prod_cons]
      rw [Finset.sum_congr rfl H,ih,←Finset.sum_mul,pow_succ,mul_comm]
    · intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro w hw₁ hw₂
      obtain ⟨u,hu,huE⟩:=Finset.mem_image.mp hw₁
      obtain ⟨v,hv,hvE⟩:=Finset.mem_image.mp hw₂
      exact hab (List.cons.inj (huE.trans hvE.symm)).1

theorem pratt_word_rpow_product (w : List ℕ) (s : ℝ) :
    (w.map (fun m : ℕ=>(m:ℝ)^s)).prod=(w.prod:ℝ)^s := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,List.prod_cons,ih,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]

theorem pratt_word_product_positive (w : List ℕ) (hW : ∀ m∈w,2≤m) :
    0<w.prod := by
  induction w with
  | nil => simp
  | cons m w ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (by have H := hW m List.mem_cons_self; omega)
      (ih (fun a ha=>hW a (List.mem_cons_of_mem _ ha)))

theorem pratt_word_multiplier_le_prod (w : List ℕ) (hW : ∀ m∈w,2≤m) :
    ∀ m∈w,m≤w.prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    intro m hm
    have hp := pratt_word_product_positive w (fun b hb=>hW b (List.mem_cons_of_mem _ hb))
    have ha : 0<a := by have H := hW a List.mem_cons_self; omega
    rw [List.prod_cons]
    rcases List.mem_cons.mp hm with rfl|hm'
    · exact Nat.le_mul_of_pos_right _ hp
    · exact (ih (fun b hb=>hW b (List.mem_cons_of_mem _ hb)) m hm').trans
        (Nat.le_mul_of_pos_left _ ha)

/-- Exact Rankin simplex bound for the true finite family of multiplier
products, with no independence assumption about the nested primes. -/
theorem pratt_word_harmonic_Rankin (X k : ℕ) (s : ℝ) (hs : 0<s)
    (W : Finset (List ℕ))
    (hW : ∀ w∈W,w.length=k ∧ (∀ m∈w,2≤m) ∧ w.prod≤X) :
    (∑ w∈W,1/(w.prod:ℝ))≤(X:ℝ)^s*(1/s)^k := by
  classical
  let T := Finset.Icc 2 X
  let g (m : ℕ) := (m:ℝ)^(-(1+s))
  have hSub : W⊆prattFixedWords T k := by
    intro w hw
    obtain ⟨hl,hP,hX⟩:=hW w hw
    rw [←hl]
    exact pratt_fixed_words_mem T w
      (fun m hm=>Finset.mem_Icc.mpr ⟨hP m hm,(pratt_word_multiplier_le_prod w hP m hm).trans hX⟩)
  have hLoc (w : List ℕ) (hw : w∈W) :
      1/(w.prod:ℝ)≤(X:ℝ)^s*(w.map g).prod := by
    obtain ⟨hl,hP,hX⟩:=hW w hw
    have hp : 0<(w.prod:ℝ) := by exact_mod_cast pratt_word_product_positive w hP
    rw [show (w.map g).prod=(w.prod:ℝ)^(-(1+s)) from pratt_word_rpow_product _ _]
    calc
      _ = (w.prod:ℝ)^s*(w.prod:ℝ)^(-(1+s)) := by
        rw [←Real.rpow_add hp,show s+-(1+s)=(-1:ℝ) by ring,Real.rpow_neg_one,one_div]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hp.le (by exact_mod_cast hX) hs.le) (by positivity)
  calc
    _ ≤ ∑ w∈W,(X:ℝ)^s*(w.map g).prod := Finset.sum_le_sum hLoc
    _ = (X:ℝ)^s*(∑ w∈W,(w.map g).prod) := by rw [Finset.mul_sum]
    _ ≤ (X:ℝ)^s*(∑ w∈prattFixedWords T k,(w.map g).prod) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hg (w : List ℕ) : 0≤(w.map g).prod := by
        induction w with
        | nil => simp
        | cons m w ih =>
          rw [List.map_cons,List.prod_cons]
          exact mul_nonneg (by dsimp [g]; positivity) ih
      exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun w _ _=>hg w)
    _ = (X:ℝ)^s*(∑ a∈T,g a)^k := by rw [pratt_fixed_words_product_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (Finset.sum_nonneg (fun a _=>by dsimp [g]; positivity))
      exact pratt_rankin_harmonic_finite s hs T (fun m hm=>(Finset.mem_Icc.mp hm).1)

#print axioms pratt_word_harmonic_Rankin
end
end Pratt
