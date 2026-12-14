import Suite.PrattV14HighModesExpansion

namespace Pratt
open scoped BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 1550000

theorem even_moment_signed_product (k : ℕ) (z : ℂ) :
    ((‖z‖^(2*k):ℝ):ℂ) =
      ∏ i : Fin (2*k),signedComplexValue (decide (k ≤ i.val)) z := by
  rw [two_mul]
  rw [Fin.prod_univ_add (a:=k) (b:=k)]
  have hleft (i : Fin k) : signedComplexValue (decide (k≤(Fin.castAdd k i).val)) z=z := by
    simp [signedComplexValue,not_le_of_gt i.isLt]
  have hright (i : Fin k) : signedComplexValue (decide (k≤(Fin.natAdd k i).val)) z=conj z := by
    simp [signedComplexValue,Nat.le_add_right]
  simp_rw [hleft,hright,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have HH : ((‖z‖^2:ℝ):ℂ)=z*conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [← mul_pow,← HH,← Complex.ofReal_pow,← pow_mul,two_mul]

def denominatorTupleImage (R : Finset ℕ) (t : ℕ) : Finset (Fin t→ℕ) := by
  classical
  exact (Finset.univ : Finset (Fin t→↥R)).image (fun r i=>(r i).val)

def denominatorTupleImageEquiv (R : Finset ℕ) (t : ℕ) :
    (Fin t→↥R) ≃ ↥(denominatorTupleImage R t) := by
  classical
  apply Equiv.ofBijective (fun r=>⟨fun i=>(r i).val,Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩⟩)
  constructor
  · intro a b H
    funext i
    exact Subtype.ext (congrFun (congrArg Subtype.val H) i)
  · intro a
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp a.prop
    exact ⟨r,Subtype.ext hr⟩

theorem denominatorTupleImage_mem (R : Finset ℕ) (t : ℕ) (r : Fin t→ℕ)
    (hr : r∈denominatorTupleImage R t) : ∀ i,r i∈R := by
  classical
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hr
  exact fun i=>(v i).prop

theorem denominatorTupleImageEquiv_val (R : Finset ℕ) (t : ℕ) (r : Fin t→↥R) :
    (denominatorTupleImageEquiv R t r).val=fun i=>(r i).val := rfl

/-- Direct genuine high-mode moment on the original residue interval:
    exact primitive main term + exact total period endpoint remainder.
    There is no assumed stochastic independence in this theorem. -/
theorem actualHighFrequency_even_moment_bound
    (R : Finset ℕ) (Z k q N : ℕ)
    (hR : ∀ r∈R,Squarefree r ∧ r≤Z)
    (S : Finset ℕ) (M L K H : ℕ) (hS : ∀ m∈S,m≤2*M) (hcard : S.card≤2*M)
    (B C₀ : ℝ) (hB1 : 1≤B) (hBM : B≤M) (hC : 0≤C₀) (c : ℕ→ℂ)
    (hc : ∀ r∈R,B^2≤r ∧ ‖c r‖≤C₀/(r:ℝ) ∧
      (conductorLargeFactors L r).card≤K ∧ (∏ p∈conductorSmallFactors L r,p)≤H) :
    (∑ j∈Finset.range N,
      ‖actualHighFrequencySum R (fun r hr=>(hR r hr).1) S c (q+j)‖^(2*k)) ≤
      (N:ℝ)*((C₀^(2*k)*((3*(M:ℝ))^(2*k)/(Real.sqrt B)^k)) *
        (((H+1:ℕ):ℝ)^(2*k)*(((2*k)*K:ℕ):ℝ)^((2*k)*K)*
          (2+∑ p∈cutoffPrimes Z,1/(p:ℝ))^((2*k)*K))) +
      (Z:ℝ)^(4*k)*(C₀*(S.card:ℝ))^(2*k) := by
  classical
  let sign (i : Fin (2*k)) : Bool := decide (k ≤ i.val)
  let R' := denominatorTupleImage R (2*k)
  let h' (r : ↥R') (i : Fin (2*k)) : Squarefree (r.val i) :=
    (hR _ (denominatorTupleImage_mem R (2*k) r.val r.prop i)).1
  let f (r : Fin (2*k)→↥R) := actualSignedTupleMoment (fun i=>(r i).val)
    (fun i=>(hR _ (r i).prop).1) S c sign q N
  let g (j : ℕ) := ‖actualHighFrequencySum R (fun r hr=>(hR r hr).1) S c (q+j)‖^(2*k)
  have Hexpand : ((∑ j∈Finset.range N,g j):ℝ) = Complex.re (∑ r,f r) := by
    have H := actualHighFrequency_expansion R (fun r hr=>(hR r hr).1) S c sign q N
    simp only [sign,← even_moment_signed_product] at H
    have HR := congrArg Complex.re H
    change Complex.re (∑ j∈Finset.range N,(g j:ℂ)) = _ at HR
    rw [← Complex.ofReal_sum,Complex.ofReal_re] at HR
    exact HR
  have hcardR : R.card≤Z := by
    have hSub : R⊆Finset.Icc 1 Z := by
      intro r hr
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hR r hr).1.ne_zero,(hR r hr).2⟩
    have H := Finset.card_le_card hSub
    simpa using H
  let MTerm (r : Fin (2*k)→↥R) := actualPrimitiveMomentContribution (fun i=>(r i).val)
      (fun i=>(hR _ (r i).prop).1) S c
  let E := (Z:ℝ)^(2*k)*(C₀*(S.card:ℝ))^(2*k)
  have Hf (r : Fin (2*k)→↥R) : ‖f r‖≤(N:ℝ)*MTerm r+E := by
    have H := actualSignedTupleMoment_le (fun i=>(r i).val) (fun i=>(hR _ (r i).prop).1)
      S c sign q N Z (fun i=>(hR _ (r i).prop).2)
      C₀ hC (fun i=>(hc _ (r i).prop).2.1)
    simpa [f,MTerm,E] using H
  have Hmain := actual_moment_main_sum_bound k K L H Z R' S M hS hcard B C₀ hB1 hBM hC c
    (fun r hr i=>by
      have H := denominatorTupleImage_mem R (2*k) r hr i
      exact ⟨(hR _ H).1,(hR _ H).2,(hc _ H).1,(hc _ H).2.1,(hc _ H).2.2.1,(hc _ H).2.2.2⟩)
  have HM : (∑ r,MTerm r)=∑ r : ↥R',actualPrimitiveMomentContribution r.val (h' r) S c := by
    apply Fintype.sum_equiv (denominatorTupleImageEquiv R (2*k))
    intro r
    unfold MTerm h'
    rfl
  have HE : (Fintype.card (Fin (2*k)→↥R):ℝ)*E ≤
      (Z:ℝ)^(4*k)*(C₀*(S.card:ℝ))^(2*k) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow]
    have hcR : (R.card:ℝ)≤(Z:ℝ) := by exact_mod_cast hcardR
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      hcR (2*k)) (show 0≤E by dsimp [E]; positivity)).trans_eq
    unfold E
    rw [← mul_assoc,← pow_add,show 2*k+2*k=4*k by omega]
  rw [Hexpand]
  calc
    _ ≤ ‖∑ r,f r‖ := Complex.re_le_norm _
    _ ≤ ∑ r,‖f r‖ := norm_sum_le _ _
    _ ≤ ∑ r,((N:ℝ)*MTerm r+E) := Finset.sum_le_sum (fun r _=>Hf r)
    _ = (N:ℝ)*(∑ r,MTerm r)+(Fintype.card (Fin (2*k)→↥R):ℝ)*E := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (by rw [HM]; exact Hmain) (by positivity)) HE

#print axioms even_moment_signed_product
#print axioms actualHighFrequency_even_moment_bound
end
end Pratt
