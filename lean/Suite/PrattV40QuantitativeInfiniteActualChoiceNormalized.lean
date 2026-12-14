import Suite.PrattV40QuantitativeInfiniteActualTraceProjection

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

def sourceInfiniteSupportedAt (P : Finset ℕ) (b : SourceInfiniteState) : Prop :=
  ∀ p : SourcePrimeIndex,b p=1 → p.val∈P

theorem sourceInfiniteChoice_prime_support {P : Finset ℕ} (b : SourceInfiniteState)
    (hb : sourceInfiniteSupportedAt P b) (u : SourceInfiniteChoice b) : u.m.primeFactors⊆P := by
  intro p hp
  obtain ⟨hPr,hd,_⟩:=Nat.mem_primeFactors.mp hp
  let q : SourcePrimeIndex := ⟨p,hPr⟩
  have H := u.valid q
  have hD : (u.m:ZMod q.val)=0 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  rw [hD,zero_mul,zero_add] at H
  exact hb q (Units.ext H.symm)

theorem sourceInfiniteChoice_project_surjective {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (b : SourceInfiniteState) (hb : sourceInfiniteSupportedAt P b) :
    Function.Surjective (sourceInfiniteChoice_project hP b) := by
  intro v
  let m := smoothChoiceMultiplier v
  have hm : 0<m := by
    unfold m smoothChoiceMultiplier actualSmoothMultiplier
    exact Finset.prod_pos (fun p _=>pow_pos (hP p.val.val p.val.property).pos _)
  have hSmooth : m.primeFactors⊆P :=
    fun p hp=>smoothChoice_multiplier_prime_support v p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  have hOut (p : SourcePrimeIndex) (hp : p.val∉P) : (m:ZMod p.val)≠0 ∧ (b p:ZMod p.val)-1≠0 := by
    constructor
    · intro h0
      have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h0
      exact hp (hSmooth (Nat.mem_primeFactors.mpr ⟨p.property,hd,hm.ne'⟩))
    · intro h1
      exact hp (hb p (Units.ext (sub_eq_zero.mp h1)))
  let A (p : SourcePrimeIndex) : (ZMod p.val)ˣ :=
    if hp : p.val∈P then smoothChoiceNext v ⟨p.val,hp⟩
    else by
      letI : Fact p.val.Prime := ⟨p.property⟩
      exact Units.mk0 (((b p:ZMod p.val)-1)/(m:ZMod p.val))
        (div_ne_zero (hOut p hp).2 (hOut p hp).1)
  have hValid : sourceInfiniteRowMatch b A m := by
    intro p
    by_cases hp : p.val∈P
    · have H := smoothChoice_actual_step v (⟨p.val,hp⟩ : P)
      dsimp [A]
      rw [dif_pos hp]
      simpa [sourceInfiniteAtCutoff,m,mul_comm] using H
    · letI : Fact p.val.Prime := ⟨p.property⟩
      dsimp [A]
      rw [dif_neg hp]
      change (m:ZMod p.val)*(((b p:ZMod p.val)-1)/(m:ZMod p.val))+1=_
      field_simp [hOut p hp |>.1]
  let u : {u : SourceInfiniteChoice b // u.m.primeFactors⊆P} := ⟨⟨m,hm,A,hValid⟩,hSmooth⟩
  refine ⟨u,actual_smoothChoice_multiplier_next_injective (hP:=hP) ?_⟩
  apply Prod.ext
  · exact sourceInfiniteChoice_project_word hP b u
  · change smoothChoiceNext (sourceInfiniteChoice_project hP b u)=smoothChoiceNext v
    rw [sourceInfiniteChoice_project_next]
    funext p
    change A ⟨p.val,hP p.val p.property⟩=smoothChoiceNext v p
    dsimp [A]
    rw [dif_pos p.property]

noncomputable def sourceInfiniteChoice_equiv_smooth {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (b : SourceInfiniteState) (hb : sourceInfiniteSupportedAt P b) :
    SourceInfiniteChoice b ≃ SmoothChoice P hP (sourceInfiniteAtCutoff hP b) := by
  let F : SourceInfiniteChoice b ≃ {u : SourceInfiniteChoice b // u.m.primeFactors⊆P} :=
    { toFun := fun u=>⟨u,sourceInfiniteChoice_prime_support b hb u⟩
      invFun := Subtype.val
      left_inv := fun _=>rfl
      right_inv := fun u=>Subtype.ext rfl }
  exact F.trans (Equiv.ofBijective (sourceInfiniteChoice_project hP b)
    ⟨sourceInfiniteChoice_project_injective hP b,sourceInfiniteChoice_project_surjective hP b hb⟩)

def sourceInfiniteChoiceWeight {b : SourceInfiniteState} (u : SourceInfiniteChoice b) : ℝ≥0∞ :=
  ENNReal.ofReal (1/(u.m:ℝ))

theorem source_infinite_actual_choice_normalized {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (b : SourceInfiniteState) (hb : sourceInfiniteSupportedAt P b) :
    (∑' u : SourceInfiniteChoice b,sourceInfiniteChoiceWeight u)=1 := by
  let E := sourceInfiniteChoice_equiv_smooth hP b hb
  have he (u : SourceInfiniteChoice b) : sourceInfiniteChoiceWeight u=smoothChoiceWeight (E u) := by
    unfold sourceInfiniteChoiceWeight smoothChoiceWeight E sourceInfiniteChoice_equiv_smooth
    change _=ENNReal.ofReal (1/(smoothChoiceMultiplier (sourceInfiniteChoice_project hP b
      ⟨u,sourceInfiniteChoice_prime_support b hb u⟩):ℝ))
    rw [sourceInfiniteChoice_project_word]
  simp_rw [he]
  rw [E.tsum_eq]
  exact smoothChoiceLaw_total P hP _

#print axioms source_infinite_actual_choice_normalized
end
end QuantitativePratt
