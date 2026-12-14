import Suite.MatroidV22PrivateForcedParallelZero
import Suite.MatroidV22PrivateChooseCompatible

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C]
  [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- Two compatible prescribed labels meeting an omitted group force
disjoint heavy-slot deletions. The actual residual clipping leaves every
other group's budget below the exact three-fifths cutoff. -/
theorem private_two_contact_actual_clip_caps
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (rep : C → V → E) (color : V → C) (e f : E)
    (hCompat : ∀ c,r c {e,f}=2)
    (xSlot : V → ℝ) (hxSlot : ∀ v,0≤xSlot v)
    (hFeas : ∀ c S,(∀ v∈S,color v=c) → rankLoad xSlot S≤r c (S.image (rep c)))
    (A : Finset E) (ed : E → Finset V) (x : E → ℝ) (hx : ∀ a∈A,0≤x a)
    (Own : Finset V) (p : V → ℝ)
    (hP : ∀ v,p v=rankLoad x (A.filter (fun a => v∈ed a))) (hp : ∀ v,p v≤1)
    (hOwn : ∀ v∈Own,xSlot v=p v) (hAll : ∀ v,1/2<p v → v∈Own)
    (hMeet : ∀ a∈A,∀ b∈({e,f}:Finset E),
      ∃ v∈ed a,r (color v) {b,rep (color v) v}≤1)
    (d η : ℝ) (hd : 100000≤d) (hη : 0≤η ∧ η≤1/100)
    (hCard : (Fintype.card C:ℝ)=d+1) (hW : rankLoad x A=d-η)
    (hΛ : (∑ a∈A,x a*(∑ v∈ed a,(1-p v)))≤((d+1)/d)*(rankLoad x A*η+1)) :
    ∃ z : V → ℝ, (∀ v,0≤z v ∧ z v≤xSlot v) ∧
      (∀ c S,(∀ v∈S,color v=c) → rankLoad z S≤finiteContractRank (r c) {e,f} (S.image (rep c))) ∧
      ∀ T⊆Finset.univ\Own,(∑ v∈T,(xSlot v-z v))≤3*(d+1)/5 := by
  classical
  let J : Finset E := {e,f}
  obtain ⟨z,hz,hRank,hTotal,_⟩ := private_actual_original_contraction_clip
    r hr rep color J xSlot hxSlot hFeas
  let K := Own.filter (fun v => r (color v) {e,rep (color v) v}≤1)
  let L := Own.filter (fun v => r (color v) {f,rep (color v) v}≤1)
  let Λ := ∑ a∈A,x a*(∑ v∈ed a,(1-p v))
  have hDis : Disjoint K L := by
    rw [Finset.disjoint_left]
    intro v hv hw
    have he := (Finset.mem_filter.mp hv).2
    have hf := (Finset.mem_filter.mp hw).2
    let c := color v
    have hh := parallel_insert_rank_eq (r c) (hr.mono c) (hr.submod c)
      e (rep c v) (hr.singleton c e) (hr.singleton c (rep c v)) he ({f}:Finset E)
    have hq : r c {rep c v,f}≤1 := by simpa [Finset.pair_comm] using hf
    have hL := hCompat c
    change r c {e,f}=r c {rep c v,f} at hh
    omega
  have heZero (v : V) (hv : v∈K) : z v=0 :=
    private_original_parallel_forced_zero r hr rep color J z (fun v => (hz v).1) hRank e
      (Finset.mem_insert_self _ _) v (Finset.mem_filter.mp hv).2
  have hfZero (v : V) (hv : v∈L) : z v=0 :=
    private_original_parallel_forced_zero r hr rep color J z (fun v => (hz v).1) hRank f
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) v (Finset.mem_filter.mp hv).2
  have hKcov (a : E) (ha : a∈A) (hh : ∀ v∈ed a,1/2<p v) : (ed a∩K).Nonempty := by
    obtain ⟨v,hv,he⟩ := hMeet a ha e (Finset.mem_insert_self _ _)
    exact ⟨v,Finset.mem_inter.mpr ⟨hv,Finset.mem_filter.mpr ⟨hAll v (hh v hv),he⟩⟩⟩
  have hLcov (a : E) (ha : a∈A) (hh : ∀ v∈ed a,1/2<p v) : (ed a∩L).Nonempty := by
    obtain ⟨v,hv,hf⟩ := hMeet a ha f (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact ⟨v,Finset.mem_inter.mpr ⟨hv,Finset.mem_filter.mpr ⟨hAll v (hh v hv),hf⟩⟩⟩
  have hK := private_forced_heavy_contact_cost A ed x hx p hP hp K z heZero hKcov
  have hL := private_forced_heavy_contact_cost A ed x hx p hP hp L z hfZero hLcov
  let Δ (v : V) := xSlot v-z v
  have hD0 (v : V) : 0≤Δ v := sub_nonneg.mpr (hz v).2
  have hD : (∑ v : V,Δ v)≤2*(d+1) := by
    unfold Δ
    rw [Finset.sum_sub_distrib]
    change rankLoad xSlot Finset.univ-rankLoad z Finset.univ≤_
    have hc : (J.card:ℝ)≤2 := by exact_mod_cast (show J.card≤2 by
      unfold J
      calc
        _ ≤ ({f} : Finset E).card+1 := Finset.card_insert_le _ _
        _ = 2 := by simp)
    rw [hCard] at hTotal
    have hh := mul_le_mul_of_nonneg_left hc (show 0≤d+1 by linarith)
    linarith only [hTotal,hh]
  have hDK : rankLoad x A-2*Λ≤∑ v∈K,Δ v := by
    convert hK using 1
    apply Finset.sum_congr rfl
    intro v hv
    rw [show Δ v=xSlot v-z v from rfl,hOwn v (Finset.mem_filter.mp hv).1]
  have hDL : rankLoad x A-2*Λ≤∑ v∈L,Δ v := by
    convert hL using 1
    apply Finset.sum_congr rfl
    intro v hv
    rw [show Δ v=xSlot v-z v from rfl,hOwn v (Finset.mem_filter.mp hv).1]
  have hDf := private_two_prescribed_other_deficit Own K L (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    hDis d (rankLoad x A) Λ Δ hD0 hD hDK hDL
  have hNum := (private_compatible_small_mass_deficit d (rankLoad x A) η Λ 0 hd hW hη hΛ (by norm_num)).2.2
  refine ⟨z,hz,hRank,fun T hT => ?_⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hT (fun v _ _ => hD0 v)).trans (hDf.trans hNum)

#print axioms private_two_contact_actual_clip_caps
end
end MatroidBounds
