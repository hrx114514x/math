import Suite.RankV10ActualOneRelationGroupFirstCount
namespace PPTRank
set_option maxHeartbeats 1600000

/-- Choose real proportionality classes of nonzero covectors, choosing
the sole core member as representative whenever there is one. -/
theorem actual_one_relation_proportional_partition_with_core_representatives
    {ι U : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup U] [Module ℂ U]
    (I : Finset ι) (l : ι→U→ₗ[ℂ]ℂ) (hnz : ∀ i,l i≠0)
    (core : ∀ i∈I,∀ j∈I, (∃ c:ℂ,l i=c • l j)→i=j) :
    ∃ (Γ : Type) (_ : Fintype Γ) (G : Γ→Finset ι) (rep : Γ→ι)
      (J : (Σ g,{i // i∈G g}) ≃ ι) (c : ι→ℂ),
      (∀ q,J q=q.2.1) ∧ (∀ g,rep g∈G g) ∧
      (∀ i,c i≠0) ∧ (∀ i∈I,c i=1) ∧
      (∀ g i,i∈G g→l i=c i • l (rep g)) ∧
      (∀ g i,i∈G g→∀ j,j∈G g↔∃ a:ℂ,l i=a • l j) := by
  classical
  let r (i j : ι) := ∃ c : ℂ,l i=c • l j
  have sym : ∀ {i j},r i j → r j i := by
    rintro i j ⟨c,hc⟩
    have c0 : c≠0 := fun z=>hnz i (by simpa [z] using hc)
    refine ⟨c⁻¹,?_⟩
    rw [hc,smul_smul,inv_mul_cancel₀ c0,one_smul]
  have trans : ∀ {i j k},r i j → r j k → r i k := by
    rintro i j k ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c*d,by rw [hc,hd,smul_smul]⟩
  let S : Setoid ι := ⟨r,⟨fun i=>⟨1,by rw [one_smul]⟩,sym,trans⟩⟩
  let Γ := Quotient S
  letI : Fintype Γ := Fintype.ofFinite Γ
  let f : ι→Γ := Quotient.mk S
  let G (g : Γ) := Finset.univ.filter (fun i => f i=g)
  have memG (g : Γ) (i : ι) : i∈G g↔f i=g := by simp [G]
  have surj : Function.Surjective f := Quotient.mk_surjective
  let rep (g : Γ) := if h : ∃ i∈I,f i=g then Classical.choose h else Classical.choose (surj g)
  have re (g : Γ) : f (rep g)=g := by
    by_cases H : ∃ i∈I,f i=g
    · simpa [rep,H] using (Classical.choose_spec H).2
    · simpa [rep,H] using Classical.choose_spec (surj g)
  have rr (i : ι) : r i (rep (f i)) := by
    change @Setoid.r ι S i (rep (f i))
    exact @Quotient.exact ι S i (rep (f i)) (by change f i=f (rep (f i)); rw [re])
  have coreRep (i : ι) (hi : i∈I) : rep (f i)=i := by
    have H : ∃ j∈I,f j=f i := ⟨i,hi,rfl⟩
    have h : rep (f i)∈I := by simpa [rep,H] using (Classical.choose_spec H).1
    exact (core i hi (rep (f i)) h (rr i)).symm
  let c (i : ι) := if i∈I then 1 else Classical.choose (rr i)
  have scale (i : ι) : l i=c i • l (rep (f i)) := by
    by_cases hi : i∈I
    · simp [c,hi,coreRep i hi]
    · simpa [c,hi] using Classical.choose_spec (rr i)
  let J : (Σ g,{i // i∈G g}) ≃ ι :=
    { toFun := fun q => q.2.1
      invFun := fun i => ⟨f i,⟨i,(memG _ _).mpr rfl⟩⟩
      left_inv := by rintro ⟨g,i,h⟩; have h' := (memG g i).mp h; subst g; rfl
      right_inv := fun _=>rfl }
  refine ⟨Γ,inferInstance,G,rep,J,c,fun _=>rfl,fun g=>(memG _ _).mpr (re g),?_,?_,?_,?_⟩
  · intro i z
    have H := scale i
    exact hnz i (by simpa [z] using H)
  · intro i hi
    simp [c,hi]
  · intro g i hi
    simpa [(memG _ _).mp hi] using scale i
  · intro g i hi j
    rw [memG,←(memG g i).mp hi]
    exact ⟨fun H=>@Quotient.exact ι S i j H.symm,fun H=>(@Quotient.sound ι S i j H).symm⟩
#print axioms actual_one_relation_proportional_partition_with_core_representatives
end PPTRank
