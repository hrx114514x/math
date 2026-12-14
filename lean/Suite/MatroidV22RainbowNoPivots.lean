import Suite.MatroidV22RainbowParallelCoverCriterion
import Suite.MatroidV22RainbowActualAssignment
import Suite.MatroidV22RainbowModel

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B Ω : Type} [Fintype E] [Fintype C] [Fintype B] [Fintype Ω]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty E] [Nonempty C]

/-- Literal final obstruction of rainbow.md: no positive-extreme
critical law above k−1 can have all its actual anchor families large
in every realization (equivalently, all P empty). -/
theorem sparse_rainbow_no_pivots_obstruction
    (M : SparseRainbowModel E C B)
    (hk : 1000≤Fintype.card C)
    (x q : E→ℝ) (hx : x∈(commonRankSet M.r).extremePoints ℝ) (hxP : ∀ e,0<x e)
    (hq : ∀ e,0<q e)
    (S : Ω→Finset E) (hS : ∀ o,commonRankIndependent M.r (S o))
    (hOpt : ∀ o T,commonRankIndependent M.r T → rankLoad q T≤rankLoad q (S o))
    (μ : Ω→ℝ) (hμ : ∀ o,0≤μ o) (hμ1 : ∑ o : Ω,μ o=1)
    (τ : ℝ) (hτ : 0<τ)
    (hMarg : ∀ e,(∑ o∈Finset.univ.filter (fun o => e∈S o),μ o)=x e/τ)
    (G : Ω→E→Finset E) (anchor : Ω→E→C) (w : Ω→E→ℝ)
    (hFamilies : ∀ o f,f∈S o → ∀ a∈G o f,a∉S o ∧ q a=q f ∧
      sparseActualOrdinary M.part M.loc (anchor o a,M.part (anchor o a) f) ∧
      M.part (anchor o a) a=M.part (anchor o a) f ∧
      (∀ c,c≠anchor o a → a∉actualRankClosure (M.r c) (S o)))
    (hDis : ∀ o,Set.PairwiseDisjoint (↑(S o) : Set E) (G o))
    (hw : ∀ o e,0≤w o e ∧ w o e≤x e)
    (hFeas : ∀ o c T,(∀ a∈T,a∉actualRankClosure (M.r c) (S o)) →
      rankLoad (w o) T≤finiteContractRank (M.r c) (S o) T)
    (hLarge : ∀ o f,f∈S o → (Fintype.card C:ℝ)-4*((Fintype.card C:ℝ)/100)≤rankLoad (w o) (G o f)) :
    τ≤(Fintype.card C:ℝ)-1 := by
  classical
  apply sparse_rainbow_original_parallel_cover_obstruction M.r M.hr (by omega) x hx hxP S μ hμ hμ1 τ hτ hMarg
  intro o e he
  let k := (Fintype.card C:ℝ)
  let H := k/100
  let ord := sparseActualOrdinary M.part M.loc
  have hk' : (1000:ℝ)≤k := by dsimp [k]; exact_mod_cast hk
  have hH : 0≤H := by dsimp [H,k]; positivity
  have hExc (a : E) : (((Finset.univ : Finset C).filter (fun c => ¬ord (c,M.part c a))).card:ℝ)≤H := by
    let T := (Finset.univ : Finset C).filter (fun c => ¬ord (c,M.part c a))
    let φ (c : C) := (c,M.part c a)
    have hSub : T.image φ⊆(Finset.univ : Finset (C×B)).filter (fun p => M.part p.1 a=p.2 ∧ ¬ord p) := by
      intro p hp
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,(Finset.mem_filter.mp hc).2⟩
    have h := Finset.card_le_card hSub
    rw [Finset.card_image_of_injective _ (fun c j h => congrArg Prod.fst h)] at h
    exact (by exact_mod_cast h : (T.card:ℝ)≤_).trans (M.sparse a)
  have hDeg (f : E) (hf : f∈S o) (a : E) (ha : a∈G o f) :=
    sparse_rainbow_actual_cross_degree M.r M.hr M.part M.loc M.sum M.zero M.mono (S o)
      (hS o) x (w o) q hx.1 (hw o) hq (hOpt o) f hf (G o f) (anchor o)
      (hFamilies o f hf) (hFeas o) k H rfl (hLarge o f hf) a ha (hExc a)
  obtain ⟨f,hf,_,⟨c,hc⟩,_⟩ := sparse_rainbow_actual_assignment M.r M.hr M.part M.loc
    M.sum M.zero M.mono M.submod M.card (S o) ∅ (S o) (hS o) (Finset.empty_subset _)
    (by rw [Finset.sdiff_empty]) (G o) (hDis o) (anchor o) x q (w o) hx.1 (hw o) hq (hOpt o)
    (hFamilies o) (hFeas o) k H hk' rfl hH le_rfl M.sparse (hLarge o) hDeg
    (Finset.empty_union _) e he (fun c => by simpa [finiteContractRank,M.hr.zero] using M.hr.singleton c e)
  exact ⟨c,f,hf,by simpa [finiteContractRank,M.hr.zero] using hc⟩

#print axioms sparse_rainbow_no_pivots_obstruction
end
end MatroidBounds
