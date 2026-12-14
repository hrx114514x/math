import Suite.MatroidV22SparseLiteralExpectation
import Suite.MatroidV22SparseCriticalLaw

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

theorem sparse_literal_closed_selected_mass
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r) (S : Finset E)
    (hS : ∀ c,r c S=S.card)
    (q x : E→ℝ) (hq : ∀ a,0<q a) (hx : ∀ a,0≤x a) (hX : ∀ c T,rankLoad x T≤r c T)
    (hOpt : ∀ T,(∀ c,r c T=T.card) → rankLoad q T≤rankLoad q S) :
    rankLoad x Finset.univ≤(Fintype.card C:ℝ)*(S.card:ℝ) := by
  classical
  have hCover : (Finset.univ : Finset E)⊆(Finset.univ : Finset C).biUnion
      (fun c => actualRankClosure (r c) S) := by
    intro e he
    apply Classical.byContradiction
    intro hnot
    let c₀ := Classical.choice (inferInstance : Nonempty C)
    have hNot : e∉S := fun he' => hnot (Finset.mem_biUnion.mpr
      ⟨c₀,Finset.mem_univ _,subset_actualRankClosure (r c₀) S he'⟩)
    have hI (c : C) : r c (insert e S)=(insert e S).card := by
      have hneq : r c (insert e S)≠r c S := fun h => hnot
        (Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
      have hLo := hr.mono c (Finset.subset_insert e S)
      have hHi := hr.step c S e
      rw [hS c] at hLo hHi hneq
      rw [Finset.card_insert_of_not_mem hNot]
      omega
    have hh := hOpt (insert e S) hI
    unfold rankLoad at hh
    rw [Finset.sum_insert hNot] at hh
    exact (not_le_of_gt (hq e)) (by linarith only [hh])
  calc
    _ ≤ rankLoad x ((Finset.univ : Finset C).biUnion (fun c => actualRankClosure (r c) S)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover (fun a _ _ => hx a)
    _ ≤ ∑ c : C,rankLoad x (actualRankClosure (r c) S) :=
      sparse_load_biUnion_le Finset.univ _ x hx
    _ ≤ ∑ _c : C,(S.card:ℝ) := Finset.sum_le_sum (fun c _ => by
      have hh := hX c (actualRankClosure (r c) S)
      rw [actualRankClosure_rank (r c) (hr.mono c) (hr.submod c),hS c] at hh
      exact hh)
    _ = _ := by simp

/-- The exact fractional (k−1) inclusion for the original sparse
direct-sum matroid theorem, on a common loopless ground set. -/
theorem sparse_exact_weighted_fractional_ryser
    (M : SparseExactModel E C B) (d : ℕ) (hd : 10^10≤d+1)
    (hK : Fintype.card C=d+1) :
    ∀ x∈commonRankSet M.r,
      (fun a => x a/(d:ℝ))∈Critical.LawHull (commonRankIndependent M.r) := by
  classical
  intro x hx
  apply Classical.byContradiction
  intro hFail
  have hd0 : (0:ℝ)<d := by
    have hb : 0<d := by omega
    exact_mod_cast hb
  obtain ⟨G,hg,F,N,y,τ,q,p,hy,hτ,hY,hQ,hLaw,hVal,hMarg,hMax,hSupp⟩ :=
    sparse_literal_critical_law_of_failure M (d:ℝ) hd0 ⟨x,hx,hFail⟩
  letI : DecidableEq G := hg
  letI : Fintype G := F
  let k : ℝ := (d:ℝ)+1
  have hK' : (Fintype.card C:ℝ)=k := by dsimp [k]; exact_mod_cast hK
  have hk : (10^10:ℝ)≤k := by dsimp [k]; exact_mod_cast hd
  have hτ0 : 0<τ := hd0.trans hτ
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
  let sample (o : Ω) := Classical.choice (sparse_literal_sample_construct N.r N.hr N.part N.loc
    N.sum N.zero N.mono N.submod N.card d hd hK y hBox hy.2 q hQ (S o) (hS o) (hSO o) hExc)
  have hEnd := sparse_literal_endpoint_from_samples N.r N.hr N.part N.loc N.sum N.zero ord hOrd
    y q hNonneg hy.2 hX k τ hk hK' hτ0 hτk (by dsimp [k]; linarith only [hτ])
    μ (fun o => hLaw.1 o.val) hMass S hS hM sample
  dsimp [k] at hEnd
  linarith only [hEnd,hτ]

#print axioms sparse_exact_weighted_fractional_ryser
end
end MatroidBounds
