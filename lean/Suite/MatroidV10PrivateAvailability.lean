import Suite.MatroidV10PrivateLayerCake
import Suite.MatroidV10CriticalFace

namespace MatroidBounds
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 0

/-- Exact weighted Hall inequalities for the random available-set problem in
    private_slots.tex §6. The hypotheses are about a checked deletion law;
    its construction by two-matroid intersection is not part of this lemma. -/
theorem private_availability_hall_real {E Ω : Type} [DecidableEq E] [DecidableEq Ω] [Fintype Ω]
    (G : Finset E) (x : E → ℝ) (μ : Ω → ℝ) (avail : Ω → E → Prop)
    [DecidableRel avail] (c r : ℝ)
    (hx : ∀ e ∈ G, 0 ≤ x e) (hμ : ∀ s, 0 ≤ μ s)
    (hμtotal : (∑ s : Ω, μ s) = 1)
    (hr : 0 < r) (hcr : 2*c+1/r ≤ 1)
    (hG : (∑ e ∈ G, x e) ≤ r)
    (hloss : ∀ s : Ω, (∑ e ∈ G.filter (fun e => ¬avail s e), x e) ≤ 1+c*r)
    (havail : ∀ e ∈ G, 1-c ≤ (∑ s ∈ Finset.univ.filter (fun s => avail s e), μ s))
    (A : Finset E) (hA : A ⊆ G) :
    (∑ e ∈ A, x e) / r ≤ (∑ s ∈ Finset.univ.filter (fun s => ∃ e ∈ A, avail s e), μ s) := by
  classical
  by_cases hA0 : A = ∅
  · simpa [hA0]
  by_cases hlarge : 1+c*r < ∑ e ∈ A, x e
  · have hh (s : Ω) : ∃ e ∈ A, avail s e := by
      by_contra! hno
      have hsub : A ⊆ G.filter (fun e => ¬avail s e) := by
        intro e he
        exact Finset.mem_filter.mpr ⟨hA he,hno e he⟩
      have hsum : (∑ e ∈ A, x e) ≤ ∑ e ∈ G.filter (fun e => ¬avail s e), x e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e he _ => hx e (Finset.mem_filter.mp he).1)
      linarith [hloss s]
    have hfull : (Finset.univ.filter (fun s : Ω => ∃ e ∈ A, avail s e)) = Finset.univ := by
      ext s
      simp [hh s]
    rw [hfull, hμtotal]
    exact (div_le_iff₀ hr).mpr (by simpa using
      (Finset.sum_le_sum_of_subset_of_nonneg hA (fun e he _ => hx e he)).trans hG)
  · obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
    have hsub : (Finset.univ.filter (fun s : Ω => avail s e)) ⊆
        (Finset.univ.filter (fun s : Ω => ∃ f ∈ A, avail s f)) := by
      intro s hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, e, he, (Finset.mem_filter.mp hs).2⟩
    have hp : 1-c ≤ (∑ s ∈ Finset.univ.filter (fun s => ∃ f ∈ A, avail s f), μ s) :=
      (havail e (hA he)).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => hμ s))
    have hsmall : (∑ e ∈ A, x e) / r ≤ c + 1/r := by
      apply (div_le_iff₀ hr).mpr
      have hrr : (1/r)*r=1 := div_mul_cancel₀ 1 hr.ne'
      have hs := le_of_not_gt hlarge
      rw [add_mul, hrr]
      linarith
    linarith

/-- All Hall inequalities imply a simultaneous group objective bound, with
    an actual best available representative selected in each sample. -/
theorem private_weighted_hall_objective
    {E Ω : Type} [Fintype Ω] [DecidableEq E]
    (A : Finset E) (x price : E → ℝ) (hx : ∀ e,0≤x e)
    (μ : Ω → ℝ) (hv : ∀ o,0≤μ o) (avail : Ω → E → Prop)
    (hHall : ∀ F⊆A, rankLoad x F ≤ ∑ o : Ω,if ∃ e∈F,avail o e then μ o else 0) :
    ∃ pick : Ω → Finset E,
      (∀ o, (pick o).card≤1 ∧ pick o⊆A ∧ ∀ e∈pick o,avail o e) ∧
      (∑ e ∈ A,price e*x e)≤∑ o : Ω,μ o*rankLoad price (pick o) := by
  classical
  let p (e : E) := max 0 (price e)
  let vals (o : Ω) := insert 0 ((A.filter (avail o)).image p)
  let top (o : Ω) := (vals o).max' ⟨0,Finset.mem_insert_self _ _⟩
  let V := insert 0 (A.image p)
  let M := V.max' ⟨0,Finset.mem_insert_self _ _⟩
  have hM : 0≤M := Finset.le_max' V _ (Finset.mem_insert_self _ _)
  have hP (e : E) (he : e∈A) : 0≤p e ∧ p e≤M :=
    ⟨le_max_left _ _,Finset.le_max' V _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e,he,rfl⟩))⟩
  have hTopMem (o : Ω) : top o∈vals o := Finset.max'_mem _ _
  have hT0 (o : Ω) : 0≤top o := Finset.le_max' (vals o) _ (Finset.mem_insert_self _ _)
  have hT (o : Ω) : top o≤M := by
    rcases Finset.mem_insert.mp (hTopMem o) with hz|hm
    · rwa [hz]
    · obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hm
      rw [← heq]
      exact (hP e (Finset.mem_filter.mp he).1).2
  have hTop (o : Ω) (t : ℝ) (ht : 0<t) :
      t≤top o ↔ ∃ e∈A.filter (fun e => t≤p e),avail o e := by
    constructor
    · intro h
      rcases Finset.mem_insert.mp (hTopMem o) with hz|hm
      · rw [hz] at h
        exact False.elim (not_le_of_gt ht h)
      · obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hm
        obtain ⟨heA,hev⟩ := Finset.mem_filter.mp he
        exact ⟨e,Finset.mem_filter.mpr ⟨heA,heq ▸ h⟩,hev⟩
    · rintro ⟨e,he,hev⟩
      obtain ⟨heA,heT⟩ := Finset.mem_filter.mp he
      exact heT.trans (Finset.le_max' (vals o) _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨heA,hev⟩,rfl⟩)))
  have hLayer : (∑ e ∈ A,p e*x e)≤∑ o : Ω,top o*μ o := by
    have hh := finite_superlevel_comparison A (Finset.univ : Finset Ω) x μ 0 le_rfl p top M hM hP
      (fun o _ => ⟨hT0 o,hT o⟩) (by
        intro t ht
        have hH := hHall (A.filter (fun e => t≤p e)) (Finset.filter_subset _ _)
        simp only [rankLoad,Finset.sum_filter,add_zero]
        simpa only [hTop _ _ ht,rankLoad,Finset.sum_filter] using hH)
    simpa using hh
  have hPick (o : Ω) : ∃ S : Finset E, S.card≤1 ∧ S⊆A ∧
      (∀ e∈S,avail o e) ∧ rankLoad price S=top o := by
    by_cases ht : top o=0
    · exact ⟨∅,by simp,Finset.empty_subset _,by simp,by simp [rankLoad,ht]⟩
    have hPos : 0<top o := lt_of_le_of_ne (hT0 o) (Ne.symm ht)
    obtain ⟨e,he,hev⟩ := (hTop o (top o) hPos).mp le_rfl
    have heA := (Finset.mem_filter.mp he).1
    have heP := (Finset.mem_filter.mp he).2
    have hP' : p e=top o := le_antisymm (Finset.le_max' (vals o) _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨heA,hev⟩,rfl⟩))) heP
    have hprice : price e=p e := by
      symm
      apply max_eq_right
      apply le_of_not_gt
      intro hn
      have hh : p e=0 := max_eq_left hn.le
      exact ht (hP'.symm.trans hh)
    exact ⟨{e},by simp,Finset.singleton_subset_iff.mpr heA,
      fun f hf => (Finset.mem_singleton.mp hf).symm ▸ hev,by simpa [rankLoad] using hprice.trans hP'⟩
  choose S hS using hPick
  refine ⟨S,fun o => ⟨(hS o).1,(hS o).2.1,(hS o).2.2.1⟩,?_⟩
  calc
    _ ≤ ∑ e ∈ A,p e*x e := Finset.sum_le_sum (fun e _ =>
      mul_le_mul_of_nonneg_right (le_max_right _ _) (hx e))
    _ ≤ _ := hLayer
    _ = _ := by
      apply Finset.sum_congr rfl
      intro o _
      rw [(hS o).2.2.2,mul_comm]

#print axioms private_availability_hall_real
#print axioms private_weighted_hall_objective
end
end MatroidBounds
