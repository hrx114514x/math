import Suite.MatroidV22SparseExactEndpoint
import Suite.MatroidV22SparseNoPlaneSample
import Suite.MatroidV22SparseCriticalLaw

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

theorem sparse_exact_no_plane_gap
    (M : SparseExactModel E C B) (d : ℕ) (hd : 10^10≤d+1)
    (hK : Fintype.card C=d+1) (hNo : ¬HasFiniteProjectivePlane d) :
    ∀ x∈commonRankSet M.r,
      (fun a => x a/((d:ℝ)-1/(1000*((d:ℝ)+1))))∈Critical.LawHull (commonRankIndependent M.r) := by
  classical
  intro x hx
  apply Classical.byContradiction
  intro hFail
  let k : ℝ := (d:ℝ)+1
  have hK' : (Fintype.card C:ℝ)=k := by dsimp [k]; exact_mod_cast hK
  have hk : (10^10:ℝ)≤k := by dsimp [k]; exact_mod_cast hd
  have hk0 : 0<k := by linarith
  have hSmall : (1:ℝ)/(1000*k)≤1 := (div_le_iff₀ (show 0<1000*k by positivity)).mpr (by
    have hh : (1:ℝ)≤k := (by norm_num : (1:ℝ)≤10^10).trans hk
    linarith only [hh])
  let β : ℝ := (d:ℝ)-1/(1000*k)
  have hβ : 0<β := by
    have hd' : (2:ℝ)≤d := by exact_mod_cast (show 2≤d by omega)
    dsimp [β]
    linarith only [hd',hSmall]
  obtain ⟨G,hg,F,N,y,τ,q,p,hy,hτ,hY,hQ,hLaw,hVal,hMarg,hMax,hSupp⟩ :=
    sparse_literal_critical_law_of_failure M β hβ ⟨x,hx,hFail⟩
  letI : DecidableEq G := hg
  letI : Fintype G := F
  have hτ0 : 0<τ := hβ.trans hτ
  have hNonneg (a : G) : 0≤y a := (hY a).le
  have hBox (a : G) : 0≤y a ∧ y a≤1 := by
    refine ⟨hNonneg a,?_⟩
    let c := Classical.choice (inferInstance : Nonempty C)
    have hh := hy.2 c {a}
    rw [N.hr.singleton c a] at hh
    simpa [rankLoad] using hh
  have hX : 0<rankLoad y Finset.univ := by
    apply lt_of_not_ge
    intro hn
    have hZ (a : G) : y a=0 := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := y) (Finset.subset_univ ({a}:Finset G))
        (fun e _ _ => hNonneg e)
      have hle : y a≤rankLoad y Finset.univ := by simpa [rankLoad] using hsub
      exact le_antisymm (hle.trans hn) (hNonneg a)
    have hh : Critical.objective q y=0 := by simp [Critical.objective,hZ]
    rw [hVal] at hh
    linarith only [hh,hτ0]
  let U := (Finset.univ : Finset (Finset G)).filter (fun A => 0<p A)
  let Ω := {A // A∈U}
  letI : Fintype Ω := Fintype.ofFinset U (fun _ => Iff.rfl)
  let S (o : Ω) := o.val
  let μ (o : Ω) := p o.val
  have hYzero (I : Finset G) (hI : I∉U) : p I=0 := le_antisymm (le_of_not_gt (fun hh =>
    hI (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))) (hLaw.1 I)
  have hMass : ∑ o : Ω,μ o=1 := by
    rw [← Finset.attach_eq_univ (s := U)]
    change (∑ o∈U.attach,p o.val)=1
    rw [Finset.sum_attach U p]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun I _ hI => hYzero I hI)).trans hLaw.2.1
  have hM (a : G) : (∑ o∈Finset.univ.filter (fun o => a∈S o),μ o)=y a/τ := by
    rw [Finset.sum_filter,← Finset.attach_eq_univ (s := U)]
    change (∑ o∈U.attach,(fun I : Finset G => if a∈I then p I else 0) o.val)=_
    rw [Finset.sum_attach U (fun I : Finset G => if a∈I then p I else 0)]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun I _ hI => by rw [hYzero I hI]; split <;> rfl)).trans
      (hMarg a)
  have hS (o : Ω) : commonRankIndependent N.r (S o) := hLaw.2.2 o.val (Finset.mem_filter.mp o.property).2
  have hSO (o : Ω) (T : Finset G) (hT : commonRankIndependent N.r T) :
      rankLoad q T≤rankLoad q (S o) := by
    change Critical.matchingScore q T≤Critical.matchingScore q o.val
    rw [hSupp o.val (Finset.mem_filter.mp o.property).2]
    exact hMax T hT
  have hτk : τ≤k := by
    have hh := sparseBrackets_mono τ hτ0.le μ (fun o => hLaw.1 o.val)
      (fun _ => rankLoad y Finset.univ) (fun o => k*((S o).card:ℝ)) (fun o =>
        (sparse_literal_closed_selected_mass N.r N.hr (S o) (hS o) q y hQ hNonneg hy.2 (hSO o)).trans_eq
          (by rw [hK']))
    rw [sparseBrackets_const τ _ μ hMass,sparseBrackets_mul] at hh
    have hCount := sparse_normalized_selector_score τ hτ0.ne' y (fun _ => 1) μ S hM (Finset.univ : Finset G)
    have hCount' : sparseBrackets τ μ (fun o => ((S o).card:ℝ))=rankLoad y Finset.univ := by
      simpa [rankLoad] using hCount
    rw [hCount'] at hh
    exact le_of_mul_le_mul_right hh hX
  let ord := sparseActualOrdinary N.part N.loc
  have hOrd (c : C) (b : B) (ho : ord (c,b)) (T : Finset G) (hT : ∀ e∈T,N.part c e=b) :
      N.loc (c,b) T≤1 := (N.mono (c,b) (show T⊆Finset.univ.filter (fun a => N.part c a=b) from
        fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT e he⟩)).trans ho
  have hExc (a : G) := N.sparse a
  simp_rw [hK'] at hExc
  have hCases (o : Ω) := sparse_literal_sample_construct_no_plane N.r N.hr N.part N.loc
    N.sum N.zero N.mono N.submod N.card d hd hK hNo y hBox hy.2 q hQ (S o) (hS o) (hSO o) hExc
  let sample (o : Ω) := (hCases o).choose
  let Q (o : Ω) := (sample o).P
  let F₁ (o : Ω) := S o\Q o
  let R (o : Ω) := (sample o).R
  let D (o : Ω) := (sample o).D
  let f (a : Ω→ℝ) := sparseBrackets τ μ a
  let b := f (fun o => ((Q o).card:ℝ))
  have hClose : k-τ≤2 := by
    dsimp [β] at hτ
    have hEq : k=(d:ℝ)+1 := rfl
    linarith only [hτ,hSmall,hEq]
  have ⟨hB,hLoss⟩ := sparse_literal_stability_loss_budget N.r N.hr N.part N.loc N.sum N.zero ord hOrd
    y q hNonneg hy.2 hX k τ hk hK' hτ0 hτk hClose
    μ (fun o => hLaw.1 o.val) hMass S hS hM sample
  have hCount : f (fun o => ((S o).card:ℝ))=rankLoad y Finset.univ := by
    simpa [rankLoad] using sparse_normalized_selector_score τ hτ0.ne' y (fun _ => 1) μ S hM (Finset.univ : Finset G)
  have hPart (o : Ω) : ((F₁ o).card:ℝ)=((S o).card:ℝ)-((Q o).card:ℝ) := by
    have hh : (F₁ o).card+(Q o).card=(S o).card := Finset.card_sdiff_add_card_eq_card (sample o).sub
    have hh' : ((F₁ o).card:ℝ)+((Q o).card:ℝ)=(S o).card := by exact_mod_cast hh
    linarith only [hh']
  have hPlane : (rankLoad y Finset.univ-b)/(2*k-3)≤f D := by
    have hh := sparseBrackets_mono τ hτ0.le μ (fun o => hLaw.1 o.val)
      (fun o => ((F₁ o).card:ℝ)/(2*(d:ℝ)-1)) D (fun o => (hCases o).choose_spec)
    have hId : (2*k-3)=(2*(d:ℝ)-1) := by dsimp [k]; ring
    have ht : f (fun o => ((F₁ o).card:ℝ))=rankLoad y Finset.univ-b := by
      change sparseBrackets τ μ (fun o => ((F₁ o).card:ℝ))=_
      simp_rw [hPart,sparseBrackets_sub]
      change f (fun o => ((S o).card:ℝ))-b=rankLoad y Finset.univ-b
      rw [hCount]
    have hDiv (a : ℝ) : a/(2*(d:ℝ)-1)=(2*(d:ℝ)-1)⁻¹*a := by ring
    simp_rw [hDiv,sparseBrackets_mul] at hh
    change (2*(d:ℝ)-1)⁻¹*f (fun o => ((F₁ o).card:ℝ))≤_ at hh
    rw [ht,← hDiv,← hId] at hh
    exact hh
  have hNon (a : Ω→ℝ) (ha : ∀ o,0≤a o) : 0≤f a :=
    mul_nonneg hτ0.le (Finset.sum_nonneg (fun o _ => mul_nonneg (hLaw.1 o.val) (ha o)))
  have hEnd := sparse_no_plane_terminal k τ (rankLoad y Finset.univ) b (f R) (f D)
    hk hX (hNon _ (fun o => by positivity)) (hNon R (fun o => (sample o).R_nonneg))
    (hNon D (fun o => (sample o).D_nonneg)) hB hLoss hPlane
  have hEq : k-1=(d:ℝ) := by dsimp [k]; ring
  rw [hEq] at hEnd
  exact (not_le_of_gt hτ) hEnd

#print axioms sparse_exact_no_plane_gap
end
end MatroidBounds
