import Suite.FKSGroupCapacityProjection

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {E : Type} [DecidableEq E]

def binLoad (jobs : Finset E) (x : E → ℝ) (label : E → E) (b : E) : ℝ :=
  ∑ e ∈ jobs.filter (fun e => label e=b),x e

def UnitPacking (jobs : Finset E) (x : E → ℝ) (label : E → E) : Prop :=
  ∀ b ∈ jobs.image label, binLoad jobs x label b ≤ 1

theorem binLoad_sum (jobs : Finset E) (x : E → ℝ) (label : E → E) :
    (∑ b ∈ jobs.image label,binLoad jobs x label b) = ∑ e ∈ jobs,x e :=
  Finset.sum_fiberwise_of_maps_to (fun j => Finset.mem_image_of_mem label) x

theorem packing_merge (jobs : Finset E) (x : E → ℝ) (label : E → E)
    (hp : UnitPacking jobs x label) (a b : E)
    (ha : a ∈ jobs.image label) (hb : b ∈ jobs.image label) (hne : a ≠ b)
    (H : binLoad jobs x label a + binLoad jobs x label b ≤ 1) :
    ∃ label' : E → E, UnitPacking jobs x label' ∧ (jobs.image label').card < (jobs.image label).card := by
  classical
  let label' (e : E) := if label e=a then b else label e
  have hdrop : jobs.image label' ⊆ (jobs.image label).erase a := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
    by_cases H : label e=a
    · exact Finset.mem_erase.mpr ⟨by simpa [label',H] using hne.symm,by simpa [label',H] using hb⟩
    · exact Finset.mem_erase.mpr ⟨by simpa [label',H] using H,
      by simpa [label',H] using Finset.mem_image_of_mem label he⟩
  have hcard := Finset.card_le_card hdrop
  rw [Finset.card_erase_of_mem ha] at hcard
  refine ⟨label',?_,?_⟩
  · intro z hz
    have hz' := Finset.mem_erase.mp (hdrop hz)
    by_cases H' : z=b
    · subst z
      have Heq : jobs.filter (fun e => label' e=b) =
          jobs.filter (fun e => label e=a) ∪ jobs.filter (fun e => label e=b) := by
        ext e
        by_cases H : label e=a <;> simp [label',H,hne,Finset.mem_filter,Finset.mem_union]
      have hd : Disjoint (jobs.filter (fun e => label e=a)) (jobs.filter (fun e => label e=b)) := by
        apply Finset.disjoint_left.mpr
        intro e hA hB
        exact hne ((Finset.mem_filter.mp hA).2.symm.trans (Finset.mem_filter.mp hB).2)
      unfold binLoad
      rwa [Heq,Finset.sum_union hd]
    · have Heq : jobs.filter (fun e => label' e=z) = jobs.filter (fun e => label e=z) := by
        ext e
        by_cases H : label e=a <;> simp [label',H,Ne.symm H',Ne.symm hz'.1,Finset.mem_filter]
      unfold binLoad
      rw [Heq]
      exact hp z hz'.2
  · have HC := Finset.card_pos.mpr (show (jobs.image label).Nonempty from ⟨a,ha⟩)
    omega

theorem pair_heavy_sum_strict (weights : E → ℝ) (s : Finset E)
    (hs : 2 ≤ s.card)
    (H : ∀ a ∈ s, ∀ b ∈ s, a≠b → 1 < weights a+weights b) :
    (s.card:ℝ)/2 < ∑ a ∈ s,weights a := by
  classical
  obtain ⟨m,hm,Hmin⟩ := Finset.exists_min_image s weights (Finset.card_pos.mp (by omega))
  by_cases B : 1/2 < weights m
  · have HT := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega : 0<s.card))
      (f := fun _ => (1:ℝ)/2) (g := weights) (fun e he => B.trans_le (Hmin e he))
    simpa [nsmul_eq_mul,div_eq_mul_inv,mul_assoc] using HT
  · have B' := le_of_not_gt B
    have hmrest : (s.erase m).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hm]
      omega
    have Hrest := Finset.sum_lt_sum_of_nonempty hmrest
      (f := fun _ => 1-weights m) (g := weights) (fun e he => by
        have HE := Finset.mem_erase.mp he
        have HH := H m hm e HE.2 HE.1.symm
        change 1 - weights m < weights e
        linarith only [HH])
    simp only [Finset.sum_const,nsmul_eq_mul] at Hrest
    rw [Finset.card_erase_of_mem hm,Nat.cast_sub (by omega : 1≤s.card),Nat.cast_one] at Hrest
    have Hn : (2:ℝ) ≤ s.card := by exact_mod_cast hs
    have hprod := mul_nonneg (show 0 ≤ (s.card:ℝ)-2 by linarith only [Hn])
      (sub_nonneg.mpr B')
    have Hsum := Finset.sum_erase_add s weights hm
    nlinarith only [hprod,Hsum,Hrest]

/-- The manuscript's minimum-bin packing lemma: jobs at most one and
total load ≤r/2 fit in at most r−1 used unit slots for r≥2. -/
theorem unit_packing_half_total (jobs : Finset E) (x : E → ℝ)
    (hx : ∀ e ∈ jobs, x e ≤ 1)
    (r : ℕ) (hr : 2 ≤ r) (ht : (∑ e ∈ jobs,x e) ≤ (r:ℝ)/2) :
    ∃ label : E → E, UnitPacking jobs x label ∧ (jobs.image label).card ≤ r-1 := by
  classical
  let Ok (n : ℕ) := ∃ label : E → E, UnitPacking jobs x label ∧ (jobs.image label).card=n
  have hex : ∃ n, Ok n := by
    refine ⟨(jobs.image id).card,id,?_,rfl⟩
    intro b hb
    have hb' : b ∈ jobs := by simpa using hb
    have hh : jobs.filter (fun e => id e=b) = {b} := by
      ext e
      simp only [Finset.mem_filter,id_eq,Finset.mem_singleton]
      constructor
      · exact fun H => H.2
      · intro H
        subst e
        exact ⟨hb',rfl⟩
    unfold binLoad
    rw [hh,Finset.sum_singleton]
    exact hx b hb'
  obtain ⟨label,Hpack,Hcount⟩ := Nat.find_spec hex
  refine ⟨label,Hpack,?_⟩
  by_cases Hbad : (jobs.image label).card ≤ r-1
  · exact Hbad
  exfalso
  have Hr : r ≤ (jobs.image label).card := by
    have Hlt := lt_of_not_ge Hbad
    omega
  have Hmerged (a : E) (ha : a ∈ jobs.image label) (b : E) (hb : b ∈ jobs.image label) (hne : a≠b) :
      1 < binLoad jobs x label a+binLoad jobs x label b := by
    by_cases H : 1 < binLoad jobs x label a+binLoad jobs x label b
    · exact H
    · exfalso
      obtain ⟨label',H',Hcard⟩ := packing_merge jobs x label Hpack a b ha hb hne (le_of_not_gt H)
      have H₀ := Nat.find_min' hex (show Ok (jobs.image label').card from ⟨label',H',rfl⟩)
      omega
  have Hsum := pair_heavy_sum_strict (binLoad jobs x label) (jobs.image label) (hr.trans Hr) Hmerged
  rw [binLoad_sum] at Hsum
  have Hr' : (r:ℝ) ≤ (jobs.image label).card := by exact_mod_cast Hr
  linarith only [ht,Hsum,Hr']

#print axioms packing_merge
#print axioms pair_heavy_sum_strict
#print axioms unit_packing_half_total
end
end FKS
