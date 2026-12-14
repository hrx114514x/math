import Suite.PrattResumeAttachHarmonic
import Mathlib.Data.Fintype.BigOperators

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000

def prattFactProductWords : ℕ→ℕ→Finset (List ℕ)
  | 0,X => if 1≤X then {[]} else ∅
  | k+1,X => (Finset.Icc 1 X).biUnion (fun m=>(prattFactProductWords k (X/m)).image (List.cons m))

theorem pratt_fact_product_word_mem (X : ℕ) (w : List ℕ)
    (hW : ∀ m∈w,0<m) (hProd : w.prod≤X) :
    w∈prattFactProductWords w.length X := by
  induction w generalizing X with
  | nil => simp [prattFactProductWords,show 1≤X from hProd]
  | cons m w ih =>
    have hm : 0<m := hW m (List.mem_cons_self ..)
    have product_pos (v : List ℕ) (hv : ∀ m∈v,0<m) : 0<v.prod := by
      induction v with
      | nil => simp
      | cons a v ih =>
        rw [List.prod_cons]
        exact Nat.mul_pos (hv a (List.mem_cons_self ..)) (ih (fun m hm=>hv m (List.mem_cons_of_mem _ hm)))
    have hwp : 0<w.prod := product_pos w (fun a ha=>hW a (List.mem_cons_of_mem _ ha))
    have HP : m*w.prod≤X := hProd
    have hmX := (Nat.le_mul_of_pos_right m hwp).trans HP
    have hpx : w.prod≤X/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa only [Nat.mul_comm] using HP)
    simp only [List.length_cons,prattFactProductWords]
    exact Finset.mem_biUnion.mpr ⟨m,Finset.mem_Icc.mpr ⟨hm,hmX⟩,
      Finset.mem_image.mpr ⟨w,ih (X/m) (fun a ha=>hW a (List.mem_cons_of_mem _ ha)) hpx,rfl⟩⟩

private theorem pratt_fact_product_card_succ (k X : ℕ) :
    (prattFactProductWords (k+1) X).card = ∑ m∈Finset.Icc 1 X,(prattFactProductWords k (X/m)).card := by
  rw [prattFactProductWords,Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.card_image_of_injective _ List.cons_injective]
  · intro a ha b hb Hab
    apply Finset.disjoint_left.mpr
    intro w hwa hwb
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hwa
    obtain ⟨v,_,E⟩:=Finset.mem_image.mp hwb
    exact Hab (List.cons.inj E).1.symm

/-- Summatory bound for ordered factorizations with k+1 positive factors. -/
theorem pratt_fact_product_card_bound (k X : ℕ) :
    ((prattFactProductWords (k+1) X).card:ℝ)≤(X:ℝ)*(1+Real.log (X:ℝ))^k := by
  induction k generalizing X with
  | zero =>
    rw [pratt_fact_product_card_succ]
    have E : (∑ m∈Finset.Icc 1 X,(prattFactProductWords 0 (X/m)).card)=(Finset.Icc 1 X).card := by
      calc
        _ = ∑ m∈Finset.Icc 1 X,(1:ℕ) := by
          apply Finset.sum_congr rfl
          intro m hm
          obtain ⟨hm₁,hm₂⟩:=Finset.mem_Icc.mp hm
          have HQ : 1≤X/m := (Nat.le_div_iff_mul_le hm₁).mpr (by simpa using hm₂)
          simp [prattFactProductWords,HQ]
        _ = _ := by simp
    rw [E,Nat.card_Icc]
    simp
  | succ k ih =>
    by_cases HX : X=0
    · subst X
      rw [pratt_fact_product_card_succ]
      norm_num
    have hXp : 0<X := Nat.pos_of_ne_zero HX
    have hXp' : 0<(X:ℝ) := by exact_mod_cast hXp
    have hLog : 0≤Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hXp)
    let A := (1+Real.log (X:ℝ))^k
    have hA : 0≤A := by unfold A; positivity
    have HF (m : ℕ) (hm : m∈Finset.Icc 1 X) :
        ((prattFactProductWords (k+1) (X/m)).card:ℝ)≤(X:ℝ)/(m:ℝ)*A := by
      obtain ⟨hm₁,hm₂⟩:=Finset.mem_Icc.mp hm
      have hY : 0<X/m := Nat.div_pos hm₂ hm₁
      have hY' : 0<(X/m:ℕ) := hY
      have Hlog := Real.log_le_log (show 0<((X/m:ℕ):ℝ) by exact_mod_cast hY')
        (show ((X/m:ℕ):ℝ)≤(X:ℝ) by exact_mod_cast Nat.div_le_self X m)
      have Hlog₀ := Real.log_nonneg (show 1≤((X/m:ℕ):ℝ) by exact_mod_cast hY)
      exact (ih (X/m)).trans (mul_le_mul (Nat.cast_div_le : ((X/m:ℕ):ℝ)≤(X:ℝ)/(m:ℝ))
        (pow_le_pow_left₀ (by linarith only [Hlog₀]) (add_le_add_left Hlog 1) k) (by positivity) (by positivity))
    rw [pratt_fact_product_card_succ,Nat.cast_sum]
    calc
      _ ≤ ∑ m∈Finset.Icc 1 X,(X:ℝ)/(m:ℝ)*A := Finset.sum_le_sum HF
      _ = (X:ℝ)*A*(∑ m∈Finset.Icc 1 X,1/(m:ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _=>by ring)
      _ ≤ (X:ℝ)*A*(1+Real.log (X:ℝ)) := by
        have HH := pratt_harmonic_multipliers_le_log (Finset.Icc 1 X) X 1 (by norm_num)
          (fun _ h=>Finset.mem_Icc.mp h)
        rw [one_mul] at HH
        exact mul_le_mul_of_nonneg_left HH (mul_nonneg hXp'.le hA)
      _ = _ := by unfold A; rw [pow_succ]; ring

#print axioms pratt_fact_product_card_bound
end
end Pratt
