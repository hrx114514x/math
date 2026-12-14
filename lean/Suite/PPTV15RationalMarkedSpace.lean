import Suite.PPTV15RationalIntersection
import Suite.PPTV15RationalAssembly

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {R A : Type} [Fintype R] [Fintype A] [DecidableEq R] [DecidableEq A]
local notation "D" => (R→A)
local notation "W" => D→ℂ

theorem wordReplace_eval_factor (α v : A→ℂ) (r : R) (x : D) :
    wordReplace α r v x = v (x r)*(∏ s∈Finset.univ.erase r, α (x s)) := by
  unfold wordReplace tensorProductVec
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r),Function.update_self,mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem wordDouble_eval_factor (α u v : A→ℂ) (r s : R) (hn : r≠s) (x : D) :
    wordDouble α r s u v x = u (x r)*v (x s)*(∏ j∈(Finset.univ.erase r).erase s, α (x j)) := by
  unfold wordDouble tensorProductVec
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r),Function.update_of_ne hn,Function.update_self,
    ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hn.symm,Finset.mem_univ _⟩),
    Function.update_self]
  have h : (∏ j∈(Finset.univ.erase r).erase s,
      (Function.update (Function.update (fun _ => α) r u) s v) j (x j)) =
      ∏ j∈(Finset.univ.erase r).erase s, α (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    obtain ⟨e,hj⟩ := Finset.mem_erase.mp hj
    rw [Function.update_of_ne e,Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [h]
  ring

theorem wordReplace_fincomb {I : Type} [Fintype I] (α : A→ℂ) (r : R) (c : I→ℂ) (u : I→A→ℂ) :
    wordReplace α r (∑ i,c i•u i)=∑ i,c i•wordReplace α r (u i) := by
  ext x
  simp only [wordReplace_eval_factor,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem wordDouble_fincomb {I J : Type} [Fintype I] [Fintype J]
    (α : A→ℂ) (r s : R) (h : r≠s) (c : I→ℂ) (d : J→ℂ) (u : I→A→ℂ) (v : J→A→ℂ) :
    wordDouble α r s (∑ i,c i•u i) (∑ j,d j•v j) =
      ∑ i, ∑ j,(c i*d j)•wordDouble α r s (u i) (v j) := by
  ext x
  simp only [wordDouble_eval_factor _ _ _ _ _ h,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem canonical_vec_combination (v : A→ℂ) :
    (∑ j : A,v j•(Pi.single j (1:ℂ) : A→ℂ))=v := by
  ext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

/-- All full marked tensor spaces have rational column spanning
data from the old rational U_i, including the arbitrary second
slot (expanded in the fixed coordinate basis). -/
theorem rational_fullMarkedSpace (α : A→ℂ) (ar : ∀ i, CoeffRat (α i)) (r : R)
    (U : Submodule ℂ (A→ℂ)) (hU : RationalColumnSpan U) :
    RationalColumnSpan (fullMarkedSpace α r U) := by
  classical
  obtain ⟨n,E,hE⟩ := hU
  let e (j : Fin n) : A→ℂ := fun d => (E d j:ℂ)
  let I := Fin n ⊕ (R×Fin n×A)
  let g (i : I) : W := match i with
    | Sum.inl j => wordReplace α r (e j)
    | Sum.inr p => if h : r≠p.1 then wordDouble α r p.1 (e p.2.1) (Pi.single p.2.2 1) else 0
  have eU (j : Fin n) : e j∈U := (hE _).mpr ⟨Pi.single j 1,by
    rw [Matrix.mulVec_single_one]; rfl⟩
  have vE (v : A→ℂ) (hv : v∈U) : ∃ c : Fin n→ℂ, v=∑ i,c i•e i := by
    obtain ⟨c,hc⟩ := (hE _).mp hv
    refine ⟨c,?_⟩
    rw [← hc]
    ext i
    simp [cplxRatBasis,Matrix.mulVec,dotProduct,e,mul_comm]
  have eSp : fullMarkedSpace α r U = Submodule.span ℂ (Set.range g) := by
    unfold fullMarkedSpace
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro w (⟨v,hv,rfl⟩|⟨v,hv,t,b,ht,rfl⟩)
      · obtain ⟨c,hc⟩ := vE v hv
        rw [hc,wordReplace_fincomb]
        apply Submodule.sum_mem
        intro i _
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i,rfl⟩)
      · obtain ⟨c,hc⟩ := vE v hv
        rw [hc,← canonical_vec_combination b,wordDouble_fincomb _ _ _ ht]
        apply Submodule.sum_mem
        intro i _
        apply Submodule.sum_mem
        intro j _
        apply Submodule.smul_mem
        apply Submodule.subset_span
        exact ⟨Sum.inr (t,i,j),by simp [g,ht]⟩
    · apply Submodule.span_le.mpr
      rintro w ⟨i,rfl⟩
      cases i with
      | inl i => exact Submodule.subset_span (Or.inl ⟨e i,eU i,rfl⟩)
      | inr p =>
        by_cases h : r≠p.1
        · have ee : g (Sum.inr p)=wordDouble α r p.1 (e p.2.1) (Pi.single p.2.2 1) := by simp [g,h]
          rw [ee]
          exact Submodule.subset_span (Or.inr ⟨e p.2.1,eU _,p.1,Pi.single p.2.2 1,h,rfl⟩)
        · have ee : g (Sum.inr p)=0 := by simp [g,h]
          rw [ee]
          exact Submodule.zero_mem _
  have gr (i : I) (d : D) : CoeffRat (g i d) := by
    cases i with
    | inl i => exact wordReplace_rat α (e i) r ar (fun d => ⟨E d i,rfl⟩) d
    | inr p =>
      by_cases h : r≠p.1
      · simp only [g,dif_pos h]
        apply wordDouble_rat _ _ _ _ _ ar (fun d => ⟨E d p.2.1,rfl⟩) _ d
        intro d
        by_cases e : d=p.2.2
        · subst d; simpa using coeffRat_one
        · simpa [Pi.single_apply,e] using coeffRat_zero
      · simpa only [g,dif_neg h,Pi.zero_apply] using coeffRat_zero
  let G : Matrix D I ℚ := fun d i => Classical.choose (gr i d)
  obtain ⟨m,E',_,h'⟩ := rational_span_select_basis G
  refine ⟨m,E',fun v => ?_⟩
  rw [eSp,Submodule.mem_span_range_iff_exists_fun]
  rw [← h' v]
  constructor <;> rintro ⟨c,hc⟩ <;> refine ⟨c,?_⟩ <;> rw [← hc] <;> ext d
  all_goals
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,cplxRatBasis,
      Matrix.map_apply,mul_comm]
    have h (i : I) : (Rat.castHom ℂ) (G d i)=g i d := Classical.choose_spec (gr i d)
    simp only [h]

#print axioms rational_fullMarkedSpace
end
end LeanSuite.PPTSlot
