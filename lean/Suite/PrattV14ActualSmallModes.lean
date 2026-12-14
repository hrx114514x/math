import Suite.PrattV14HighModesSieveIdentity
import Suite.PrattV14MomentSmallModes

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 950000

theorem dyadicFourier_eq_intervalFourier (r M : ℕ) [NeZero r] (a : ZMod r) :
    actualMomentFourierComplex r (Finset.Ioc M (2*M)) a = intervalFourier r (M+1) M a := by
  unfold actualMomentFourierComplex intervalFourier
  symm
  apply Finset.sum_bij (fun i _=>M+1+i)
  · intro i hi
    apply Finset.mem_Ioc.mpr
    have H := Finset.mem_range.mp hi
    omega
  · intro i _ j _ H
    omega
  · intro m hm
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hm
    exact ⟨m-(M+1),Finset.mem_range.mpr (by omega),by omega⟩
  · intro _ _
    rfl

/-- Exact uniform small-conductor contribution on the actual dyad,
    using complete periods (not crude interval length). -/
theorem actualSmallFrequency_bound (R : Finset ℕ) (Y M q : ℕ)
    (hR : ∀ r∈R,Squarefree r ∧ 1<r ∧ r≤Y)
    (c : ℕ→ℂ) (B : ℝ) (hB : 0≤B) (hc : ∀ r∈R,‖c r‖≤B/(r:ℝ)) :
    ‖actualHighFrequencySum R (fun r hr=>(hR r hr).1) (Finset.Ioc M (2*M)) c q‖≤B*(Y:ℝ)^2 := by
  classical
  letI (r : ↥R) : NeZero r.val := ⟨(hR r.val r.prop).1.ne_zero⟩
  unfold actualHighFrequencySum
  have hcardR : R.card≤Y := by
    have H : R⊆Finset.Icc 1 Y := fun r hr=>Finset.mem_Icc.mpr
      ⟨(hR r hr).2.1.le,(hR r hr).2.2⟩
    simpa using Finset.card_le_card H
  have hcount (r : ↥R) : Fintype.card (PrimitiveFreqAtom r.val)≤r.val :=
    (Fintype.card_le_of_injective (fun a : PrimitiveFreqAtom r.val=>a.val) Subtype.val_injective).trans_eq
      (ZMod.card r.val)
  have hcard : (Fintype.card (ActualHighMode R):ℝ)≤(Y:ℝ)^2 := by
    rw [Fintype.card_sigma]
    have hn : (∑ r : ↥R,Fintype.card (PrimitiveFreqAtom r.val))≤Y^2 := by
      calc
        _ ≤ ∑ _r : ↥R,Y := Finset.sum_le_sum (fun r _=>(hcount r).trans (hR r.val r.prop).2.2)
        _ = R.card*Y := by simp
        _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right Y hcardR
    exact_mod_cast hn
  have hAtom (x : ActualHighMode R) :
      ‖c x.1.val*actualMomentFourierComplex x.1.val (Finset.Ioc M (2*M)) x.2.val *
         ZMod.stdAddChar (-(x.2.val*squarefreeNegInvPerm x.1.val
           (hR x.1.val x.1.prop).1 (q:ZMod x.1.val)))‖≤B := by
    have hNZ : x.2.val≠0 := by
      intro H
      have H' := x.2.prop
      rw [H,ZMod.val_zero,Nat.coprime_zero_left] at H'
      exact (ne_of_gt (hR x.1.val x.1.prop).2.1) H'
    have Hfour := nonzero_intervalFourier_le_modulus x.1.val (M+1) M x.2.val hNZ
    rw [norm_mul,norm_mul,dyadicFourier_eq_intervalFourier,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
    have HP : 0<(x.1.val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (hR x.1.val x.1.prop).1.ne_zero
    exact (mul_le_mul (hc x.1.val x.1.prop) Hfour (norm_nonneg _)
      (div_nonneg hB HP.le)).trans_eq (div_mul_cancel₀ B HP.ne')
  calc
    _ ≤ ∑ x : ActualHighMode R, _ := norm_sum_le _ _
    _ ≤ ∑ _x : ActualHighMode R,B := Finset.sum_le_sum (fun x _=>hAtom x)
    _ = (Fintype.card (ActualHighMode R):ℝ)*B := by simp [nsmul_eq_mul]
    _ ≤ _ := by rw [mul_comm B]; exact mul_le_mul_of_nonneg_right hcard hB

#print axioms actualSmallFrequency_bound
end
end Pratt
