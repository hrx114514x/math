import Suite.PrattResumeManuscriptForms

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

/-- The actual affine-sieve incidence estimate for weighted descriptions
    within one starting class. Descriptions can have different numbers
    of vertices; their finite type of nonroot labels is Fin(K d). -/
theorem pratt_affine_weighted_incidence {X : Type*} (D : Finset X) (Q : ℕ)
    (K : X→ℕ) (a b : ∀ d,Fin (K d)→ℕ) (w : X→ℝ)
    (hQ : Real.exp (10000+Real.exp 2)≤(Q:ℝ))
    (hK : ∀ d∈D,0<K d)
    (hKQ : ∀ d∈D,100000*(K d:ℝ)*Real.log (Real.log (Q:ℝ))≤Real.log (Q:ℝ))
    (hw : ∀ d∈D,0≤w d)
    (hA : ∀ d∈D,∀ i,0<a d i)
    (hD : ∀ d∈D,∀ i j,i≠j→a d i*b d j≠a d j*b d i)
    (hCoeff : ∀ d∈D,∀ i,
      (a d i:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧
      (b d i:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3))
    (r : ZMod (pratt_base_modulus (Real.log (Q:ℝ))))
    (E : Finset ℕ) (hE : E ⊆ Finset.range Q)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hLower : ∀ x∈E,δ≤∑ d∈D,
      if ((Q+1+x:ℕ):ZMod (pratt_base_modulus (Real.log (Q:ℝ))))=r ∧
        ∀ i,(a d i*(Q+1+x)+b d i).Prime then w d else 0) :
    (E.card:ℝ)*δ ≤ 2*((Q:ℝ)/(pratt_base_modulus (Real.log (Q:ℝ)):ℝ))*
      ∑ d∈D,w d * (((10000*Real.exp 12)*(K d:ℝ)*Real.log (Real.log (Q:ℝ)))/Real.log (Q:ℝ))^(K d) := by
  classical
  let OK (x : ℕ) (d : X) := ((Q+1+x:ℕ):ZMod (pratt_base_modulus (Real.log (Q:ℝ))))=r ∧
      ∀ i,(a d i*(Q+1+x)+b d i).Prime
  let H := 2*((Q:ℝ)/(pratt_base_modulus (Real.log (Q:ℝ)):ℝ))
  let rate (d : X) := (((10000*Real.exp 12)*(K d:ℝ)*Real.log (Real.log (Q:ℝ)))/Real.log (Q:ℝ))^(K d)
  change (E.card:ℝ)*δ≤H*∑ d∈D,w d*rate d
  have perD (d : X) (hd : d∈D) :
      (∑ x∈Finset.range Q,if OK x d then (1:ℝ) else 0) ≤ H*rate d := by
    have H' := pratt_manuscript_affine_forms Q (a d) (b d) hQ
      (by simpa using hK d hd) (by simpa using hKQ d hd)
      (hA d hd) (hD d hd) (hCoeff d hd) r
    have EqCast : ((∑ x∈Finset.range Q,if OK x d then (1:ℤ) else 0 : ℤ):ℝ)=
        ∑ x∈Finset.range Q,if OK x d then (1:ℝ) else 0 := by
      push_cast
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h : OK x d <;> simp [h]
    rw [← EqCast]
    convert H' using 2 <;> simp only [OK,H,rate,Fintype.card_fin] <;> congr 1
    funext x
    have hxDec : ∀ h₁ h₂ : Decidable (OK x d), @ite ℤ (OK x d) h₁ 1 0 = @ite ℤ (OK x d) h₂ 1 0 := fun h₁ h₂ => congrArg (fun h => @ite ℤ (OK x d) h 1 0) (Subsingleton.elim h₁ h₂)
    exact hxDec _ _
  calc
    _ = ∑ _∈E,δ := by simp
    _ ≤ ∑ x∈E,∑ d∈D,if OK x d then w d else 0 := Finset.sum_le_sum hLower
    _ ≤ ∑ x∈Finset.range Q,∑ d∈D,if OK x d then w d else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hE (fun x _ _=>Finset.sum_nonneg
        (fun d hd=>by split <;> simp_all))
    _ = ∑ d∈D,w d*(∑ x∈Finset.range Q,if OK x d then (1:ℝ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _=>by split <;> simp_all)
    _ ≤ ∑ d∈D,w d*(H*rate d) := Finset.sum_le_sum (fun d hd=>mul_le_mul_of_nonneg_left (perD d hd) (hw d hd))
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _=>by ring)

#print axioms pratt_affine_weighted_incidence
end
end Pratt
