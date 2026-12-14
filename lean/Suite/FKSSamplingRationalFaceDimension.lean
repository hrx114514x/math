import Suite.FKSSamplingRationalFaceDecomposition

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4600000
attribute [local instance] Classical.propDecidable
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

def samplingTightRowSpan (A : I→E→ℚ) (b : I→ℚ) (x : E→ℚ) : Submodule ℚ (E→ℚ) :=
  Submodule.span ℚ (A '' (samplingTightRows A b x : Set I))

/-- A new row with nonzero slope cannot be a linear combination of
the old tight rows. Thus each extraction increases face codimension. -/
theorem sampling_new_row_increases_span (A : I→E→ℚ) (b : I→ℚ) (x z d : E→ℚ)
    (hSub : samplingTightRows A b x⊆samplingTightRows A b z)
    (hd : ∀ i∈samplingTightRows A b x,samplingRowValue A d i=0)
    {j : I} (hJ : j∈samplingTightRows A b z) (hSlope : 0<samplingRowValue A d j) :
    samplingTightRowSpan A b x<samplingTightRowSpan A b z := by
  classical
  let L : (E→ℚ) →ₗ[ℚ] ℚ := ∑ e,d e • LinearMap.proj e
  have hL (i : I) : L (A i)=samplingRowValue A d i := by
    simp [L,LinearMap.sum_apply,Finset.sum_apply,Pi.smul_apply,samplingRowValue,smul_eq_mul,mul_comm]
  have hK : samplingTightRowSpan A b x≤LinearMap.ker L := by
    unfold samplingTightRowSpan
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact LinearMap.mem_ker.mpr ((hL i).trans (hd i hi))
  refine lt_iff_le_not_le.mpr ⟨Submodule.span_mono (Set.image_mono hSub),?_⟩
  intro H
  have Hm : A j∈samplingTightRowSpan A b z := Submodule.subset_span ⟨j,hJ,rfl⟩
  exact hSlope.ne' ((hL j).symm.trans (LinearMap.mem_ker.mp (hK (H Hm))))

theorem sampling_extract_extreme_opposite_rank_boundary (A : I→E→ℚ) (b : I→ℚ)
    (hBounds : ∀ x∈samplingRealPolytope A b,∀ e,0≤x e∧x e≤1)
    (x y : E→ℚ)
    (hx : ∀ i,samplingRowValue A x i≤b i)
    (hy : ∀ i,samplingRowValue A y i≤b i)
    (hSub : samplingTightRows A b x⊆samplingTightRows A b y)
    (hNe : x≠y) :
    ∃ (z : E→ℚ) (j : I) (α γ : ℚ),
      0<α ∧ 0<γ ∧ α+γ=1 ∧
      α=(b j-samplingRowValue A x j)/(b j-samplingRowValue A y j) ∧
      γ=(samplingRowValue A x j-samplingRowValue A y j)/(b j-samplingRowValue A y j) ∧
      0<b j-samplingRowValue A y j ∧
      (∀ i,samplingRowValue A z i≤b i) ∧
      samplingTightRowSpan A b x < samplingTightRowSpan A b z ∧
      (∀ e,x e=α*y e+γ*z e) := by
  classical
  let d := x-y
  have hD : d≠0 := fun H=>hNe (sub_eq_zero.mp H)
  have HD (i : I) : samplingRowValue A d i=samplingRowValue A x i-samplingRowValue A y i := by
    unfold samplingRowValue d
    simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  have hT (i : I) (hi : i∈samplingTightRows A b x) : samplingRowValue A d i=0 := by
    rw [HD,(sampling_tight_row_mem _ _ _ _).mp hi,
      (sampling_tight_row_mem _ _ _ _).mp (hSub hi),sub_self]
  obtain ⟨j,u,hu,hD',hU,hFeas,hStrict,hJ,hNot⟩ := sampling_tight_face_first_boundary A b x d hx hT
    (sampling_nonzero_direction_has_positive_slope A b hBounds x d hx hD)
  let s := b j-samplingRowValue A x j
  let t := samplingRowValue A x j-samplingRowValue A y j
  have ht : 0<t := by simpa only [HD,t] using hD'
  have hu' : u=s/t := by simpa only [HD,s,t] using hU
  have hs : 0<s := by
    have H := (div_pos_iff_of_pos_right ht).mp (hu' ▸ hu)
    exact H
  have Hplus : 0<s+t := add_pos hs ht
  let z (e : E) := x e+u*d e
  have Hsum : s+t=b j-samplingRowValue A y j := by unfold s t; ring
  refine ⟨z,j,s/(s+t),t/(s+t),div_pos hs Hplus,div_pos ht Hplus,?_,?_,?_,?_,hFeas,?_,?_⟩
  · rw [← add_div,div_self Hplus.ne']
  · rw [Hsum]
  · rw [Hsum]
  · exact Hsum ▸ Hplus
  · exact sampling_new_row_increases_span A b x z d hStrict.subset hT hJ hD'
  · intro e
    unfold z
    rw [hu']
    change x e=s/(s+t)*y e+t/(s+t)*(x e+s/t*(x e-y e))
    field_simp [Hplus.ne',ht.ne'] <;> ring

theorem sampling_rational_rank_decomposition (A : I→E→ℚ) (b : I→ℚ)
    (hBounds : ∀ x∈samplingRealPolytope A b,∀ e,0≤x e∧x e≤1)
    (x : E→ℚ) (hx : ∀ i,samplingRowValue A x i≤b i) :
    ∃ L : List ((E→ℚ)×ℚ),
      samplingRationalBasicAtoms A b L ∧
      L.length≤Fintype.card E-Module.finrank ℚ (samplingTightRowSpan A b x)+1 ∧
      ∀ e,samplingRationalAtomMean L e=x e := by
  classical
  let Goal (n : ℕ) := ∀ x : E→ℚ,Fintype.card E-Module.finrank ℚ (samplingTightRowSpan A b x)=n →
    (∀ i,samplingRowValue A x i≤b i) →
    ∃ L : List ((E→ℚ)×ℚ),samplingRationalBasicAtoms A b L ∧ L.length≤n+1 ∧
      ∀ e,samplingRationalAtomMean L e=x e
  have H (n : ℕ) : Goal n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hn hX
      obtain ⟨y,hy,hY,hT⟩ := sampling_rational_extreme_in_tight_face A b hBounds x hX
      by_cases heq : x=y
      · subst y
        exact ⟨[(x,1)],⟨by simpa using hy,by simp⟩,by simp,fun e=>by simp [samplingRationalAtomMean]⟩
      · obtain ⟨z,i,α,γ,hα,hγ,hαγ,_,_,_,hZ,hT',hEq⟩ :=
          sampling_extract_extreme_opposite_rank_boundary A b hBounds x y hX hY hT heq
        have hLT : Fintype.card E-Module.finrank ℚ (samplingTightRowSpan A b z)<n := by
          have ht := Submodule.finrank_lt_finrank_of_lt hT'
          have hc : Module.finrank ℚ (samplingTightRowSpan A b z)≤Fintype.card E := by
            simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (samplingTightRowSpan A b z)
          omega
        obtain ⟨L,hL,hLen,hMeans⟩ := ih _ hLT z rfl hZ
        let D : List ((E→ℚ)×ℚ) := (y,α)::L.map (fun z=>(z.1,γ*z.2))
        refine ⟨D,⟨?_,?_⟩,?_,?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with HE|HE
          · subst a
            exact ⟨hα,hy⟩
          · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp HE
            exact ⟨mul_pos hγ (hL.1 v hv).1,(hL.1 v hv).2⟩
        · change α+((L.map (fun z=>(z.1,γ*z.2))).map Prod.snd).sum=1
          rw [sampling_atoms_scale_sum,hL.2,mul_one,hαγ]
        · change (L.map _).length+1≤n+1
          rw [List.length_map]
          omega
        · intro e
          change α*y e+samplingRationalAtomMean (L.map (fun z=>(z.1,γ*z.2))) e=x e
          rw [sampling_atoms_scale_mean,hMeans,← hEq]
  exact H _ x rfl hx

#print axioms sampling_new_row_increases_span
#print axioms sampling_rational_rank_decomposition
end
end FKS
