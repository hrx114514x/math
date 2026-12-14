import Suite.PrattV14SignedPrimitiveReindex

namespace Pratt
open scoped BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev PrimitiveFreqAtom (r : ℕ) := {a : ZMod r // a.val.Coprime r}

def primitiveTupleEquiv (r : ι→ℕ) :
    ((i : ι)→PrimitiveFreqAtom (r i)) ≃ RawPrimitiveFrequency r where
  toFun a := ⟨fun i=>(a i).val,fun i=>(a i).prop⟩
  invFun a i := ⟨a.val i,a.prop i⟩
  left_inv _ := rfl
  right_inv a := by cases a; rfl

def actualMomentFourierComplex (r : ℕ) [NeZero r] (S : Finset ℕ) (a : ZMod r) : ℂ :=
  ∑ m∈S,ZMod.stdAddChar (a*(m:ZMod r))

def signedComplexValue (b : Bool) (z : ℂ) : ℂ := if b then conj z else z

theorem signedComplexValue_mul (b : Bool) (x y : ℂ) :
    signedComplexValue b (x*y)=signedComplexValue b x*signedComplexValue b y := by
  cases b <;> simp [signedComplexValue]

theorem signedComplexValue_norm (b : Bool) (z : ℂ) : ‖signedComplexValue b z‖=‖z‖ := by
  cases b <;> simp [signedComplexValue,Complex.norm_conj]

def signedPrimitiveWeight (r : ι→ℕ) [∀ i,NeZero (r i)] (S : Finset ℕ) (c : ι→ℂ)
    (sign : ι→Bool) (a : RawPrimitiveFrequency r) : ℂ :=
  ∏ i,signedComplexValue (sign i) (c i*actualMomentFourierComplex (r i) S (a.val i))

theorem signedPrimitiveWeight_norm (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) [∀ i,NeZero (r i)] (S : Finset ℕ) (c : ι→ℂ)
    (sign : ι→Bool) (a : RawPrimitiveFrequency r) :
    ‖signedPrimitiveWeight r S c sign a‖ =
      ∏ i,‖c i‖*actualMomentFourier D hD r hr S i (a.val i) := by
  unfold signedPrimitiveWeight
  simp_rw [norm_prod,signedComplexValue_norm,norm_mul]
  rfl

/-- Actual primitive coefficient absolute sum controls the genuine
    period error, with the factor r exactly cancelling C₀/r. -/
theorem primitiveAtom_abs_mass_bound (r : ℕ) [NeZero r] (S : Finset ℕ)
    (c : ℂ) (C₀ : ℝ) (hC : 0≤C₀) (hc : ‖c‖≤C₀/(r:ℝ)) :
    (∑ a : PrimitiveFreqAtom r,‖c‖*‖actualMomentFourierComplex r S a.val‖) ≤
      C₀*(S.card:ℝ) := by
  have hA : Fintype.card (PrimitiveFreqAtom r)≤r := by
    have H := Fintype.card_le_of_injective (fun a : PrimitiveFreqAtom r=>a.val) Subtype.val_injective
    exact H.trans_eq (ZMod.card r)
  have hR : 0<(r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  rw [← Finset.mul_sum]
  have H : (∑ a : PrimitiveFreqAtom r,‖actualMomentFourierComplex r S a.val‖)≤
      (r:ℝ)*(S.card:ℝ) := by
    calc
      _ ≤ ∑ _a : PrimitiveFreqAtom r,(S.card:ℝ) :=
        Finset.sum_le_sum (fun a _=>unweighted_fourier_trivial r S a.val)
      _ = (Fintype.card (PrimitiveFreqAtom r):ℝ)*(S.card:ℝ) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)
  calc
    _ ≤ (C₀/(r:ℝ))*((r:ℝ)*(S.card:ℝ)) :=
      mul_le_mul hc H (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) (by positivity)
    _ = _ := by field_simp [hR.ne'] <;> ring

theorem signedPrimitiveWeight_abs_mass (r : ι→ℕ) [∀ i,NeZero (r i)]
    [Fintype (RawPrimitiveFrequency r)] (S : Finset ℕ) (c : ι→ℂ) (sign : ι→Bool)
    (C₀ : ℝ) (hC : 0≤C₀) (hc : ∀ i,‖c i‖≤C₀/(r i:ℝ)) :
    (∑ a : RawPrimitiveFrequency r,‖signedPrimitiveWeight r S c sign a‖) ≤
      (C₀*(S.card:ℝ))^(Fintype.card ι) := by
  classical
  let e := (primitiveTupleEquiv r).symm
  have HE : (∑ a : RawPrimitiveFrequency r,‖signedPrimitiveWeight r S c sign a‖) =
      ∑ a : (i : ι)→PrimitiveFreqAtom (r i),∏ i,‖c i‖*‖actualMomentFourierComplex (r i) S (a i).val‖ := by
    apply Fintype.sum_equiv e
    intro a
    unfold signedPrimitiveWeight
    simp_rw [norm_prod,signedComplexValue_norm,norm_mul]
    rfl
  have HX := Fintype.prod_sum (fun (i : ι) (a : PrimitiveFreqAtom (r i)) =>
    ‖c i‖*‖actualMomentFourierComplex (r i) S a.val‖)
  rw [HE,← HX]
  calc
    _ ≤ ∏ _i : ι,C₀*(S.card:ℝ) := Finset.prod_le_prod
      (fun _ _=>Finset.sum_nonneg (fun _ _=>mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (fun i _=>primitiveAtom_abs_mass_bound (r i) S (c i) C₀ hC (hc i))
    _ = _ := by simp

#print axioms primitiveTupleEquiv
#print axioms signedPrimitiveWeight_abs_mass
end
end Pratt
