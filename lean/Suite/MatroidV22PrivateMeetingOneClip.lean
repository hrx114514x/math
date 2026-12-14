import Suite.MatroidV22PrivateForcedParallelZero
import Suite.MatroidV22PrivateChooseCompatible

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C]
  [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- A single prescribed label meeting the omitted group also satisfies
the actual §4 budget test for all other groups. -/
theorem private_meeting_one_contact_actual_clip_caps
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (rep : C → V → E) (color : V → C) (e : E)
    (xSlot : V → ℝ) (hxSlot : ∀ v,0≤xSlot v)
    (hFeas : ∀ c S,(∀ v∈S,color v=c) → rankLoad xSlot S≤r c (S.image (rep c)))
    (A : Finset E) (ed : E → Finset V) (x : E → ℝ) (hx : ∀ a∈A,0≤x a)
    (Own : Finset V) (p : V → ℝ)
    (hP : ∀ v,p v=rankLoad x (A.filter (fun a => v∈ed a))) (hp : ∀ v,p v≤1)
    (hOwn : ∀ v∈Own,xSlot v=p v) (hAll : ∀ v,1/2<p v → v∈Own)
    (hMeet : ∀ a∈A,
      ∃ v∈ed a,r (color v) {e,rep (color v) v}≤1)
    (d η : ℝ) (hd : 100000≤d) (hη : 0≤η ∧ η≤1/100)
    (hCard : (Fintype.card C:ℝ)=d+1) (hW : rankLoad x A=d-η)
    (hΛ : (∑ a∈A,x a*(∑ v∈ed a,(1-p v)))≤((d+1)/d)*(rankLoad x A*η+1)) :
    ∃ z : V → ℝ, (∀ v,0≤z v ∧ z v≤xSlot v) ∧
      (∀ c S,(∀ v∈S,color v=c) → rankLoad z S≤finiteContractRank (r c) {e} (S.image (rep c))) ∧
      ∀ T⊆Finset.univ\Own,(∑ v∈T,(xSlot v-z v))≤3*(d+1)/5 := by
  classical
  let J : Finset E := {e}
  obtain ⟨z,hz,hRank,hTotal,_⟩ := private_actual_original_contraction_clip
    r hr rep color J xSlot hxSlot hFeas
  let K := Own.filter (fun v => r (color v) {e,rep (color v) v}≤1)
  let Λ := ∑ a∈A,x a*(∑ v∈ed a,(1-p v))
  have heZero (v : V) (hv : v∈K) : z v=0 :=
    private_original_parallel_forced_zero r hr rep color J z (fun v => (hz v).1) hRank e
      (Finset.mem_singleton_self _) v (Finset.mem_filter.mp hv).2
  have hKcov (a : E) (ha : a∈A) (hh : ∀ v∈ed a,1/2<p v) : (ed a∩K).Nonempty := by
    obtain ⟨v,hv,he⟩ := hMeet a ha
    exact ⟨v,Finset.mem_inter.mpr ⟨hv,Finset.mem_filter.mpr ⟨hAll v (hh v hv),he⟩⟩⟩
  have hK := private_forced_heavy_contact_cost A ed x hx p hP hp K z heZero hKcov
  let Δ (v : V) := xSlot v-z v
  have hD0 (v : V) : 0≤Δ v := sub_nonneg.mpr (hz v).2
  have hD : (∑ v : V,Δ v)≤d+1 := by
    unfold Δ
    rw [Finset.sum_sub_distrib]
    change rankLoad xSlot Finset.univ-rankLoad z Finset.univ≤_
    simpa [J,hCard] using hTotal
  have hDK : rankLoad x A-2*Λ≤∑ v∈K,Δ v := by
    convert hK using 1
    apply Finset.sum_congr rfl
    intro v hv
    rw [show Δ v=xSlot v-z v from rfl,hOwn v (Finset.mem_filter.mp hv).1]
  have hDis : Disjoint K (Finset.univ\Own) := by
    rw [Finset.disjoint_left]
    exact fun v hv hh => (Finset.mem_sdiff.mp hh).2 (Finset.mem_filter.mp hv).1
  have hO := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (K∪(Finset.univ\Own)))
    (fun v _ _ => hD0 v)
  rw [Finset.sum_union hDis] at hO
  have hDf : (∑ v∈Finset.univ\Own,Δ v)≤d+1-rankLoad x A+2*Λ := by
    linarith only [hD,hDK,hO]
  have hNum := (private_compatible_small_mass_deficit d (rankLoad x A) η Λ 0 hd hW hη hΛ (by norm_num)).2.2
  refine ⟨z,hz,hRank,fun T hT => ?_⟩
  have hΛ0 : 0≤Λ := Finset.sum_nonneg (fun a ha =>
    mul_nonneg (hx a ha) (Finset.sum_nonneg (fun v _ => sub_nonneg.mpr (hp v))))
  have hCap : (∑ v∈Finset.univ\Own,Δ v)≤3*(d+1)/5 := by
    linarith only [hDf,hNum,hΛ0,hW,hη.1]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hT (fun v _ _ => hD0 v)).trans hCap

#print axioms private_meeting_one_contact_actual_clip_caps
end
end MatroidBounds
