import Suite.FranklV22ShiftKernel

namespace FranklV22ShiftTwoAtomLift
open Finset FranklV22ShiftKernel FranklV10ShiftTwoAtom
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem restrict_weighted (s : Finset J) (p w : J→ℝ) (hz : ∀ i∉s,p i=0) :
    (∑ i,p i*w i) = ∑ i∈s,p i*w i := by
  symm
  exact sum_subset (subset_univ _) (fun i _ hi => by rw [hz i hi,zero_mul])

theorem restrict_pairs (s : Finset J) (p : J→ℝ) (w : J→J→ℝ) (hz : ∀ i∉s,p i=0) :
    (∑ i,∑ j,p i*p j*w i j) = ∑ i∈s,∑ j∈s,p i*p j*w i j := by
  simp_rw [mul_assoc]
  simp_rw [←mul_sum]
  rw [restrict_weighted s p _ hz]
  apply sum_congr rfl
  intro i _
  rw [restrict_weighted s p _ hz]

/-- Pairwise cross-defect conditions imply an actual finite-law inequality
when the probability vector has at most two nonzero coordinates. -/
theorem two_atom_lift (f : ℝ→ℝ) (x L p : J→ℝ)
    (hn : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hs : (univ.filter (fun i => 0<p i)).card≤2)
    (hd : ∀ i,0≤f (x i*x i)-L i)
    (hc : ∀ i j, f (x i*x i)+f (x j*x j)-2*f (x i*x j) ≤
      (Real.sqrt (f (x i*x i)-L i)+Real.sqrt (f (x j*x j)-L j))^2) :
    0≤functional f x L p := by
  let s := univ.filter (fun i => 0<p i)
  have hz : ∀ i∉s,p i=0 := by
    intro i hi
    refine le_antisymm ?_ (hn i)
    apply le_of_not_gt
    intro hh
    exact hi (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have hmass := restrict_weighted s p (fun _ => 1) hz
  simp only [mul_one,hm] at hmass
  have hnon : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hmass
    norm_num at hmass
  unfold functional
  rw [restrict_pairs s p _ hz,restrict_weighted s p _ hz]
  by_cases he : s.card=2
  · obtain ⟨i,j,hij,hijS⟩ := card_eq_two.mp he
    rw [hijS] at hmass ⊢
    simp only [sum_insert (not_mem_singleton.mpr hij),sum_singleton] at hmass ⊢
    have hh := two_atom_minorant_square (hn i) (hn j) hmass.symm (hd i) (hd j) (hc i j)
    rw [mul_comm (x j) (x i)]
    nlinarith only [hh,sq_nonneg (p i*Real.sqrt (f (x i*x i)-L i)-p j*Real.sqrt (f (x j*x j)-L j))]
  · obtain ⟨i,hi⟩ := hnon
    have hh : s.card≤1 := by change s.card≤2 at hs; omega
    have heq : s = {i} := by
      ext j
      constructor
      · intro hj
        simpa only [mem_singleton] using (card_le_one.mp hh j hj i hi)
      · intro hj
        rwa [mem_singleton.mp hj]
    simp only [heq,sum_singleton] at hmass ⊢
    rw [←hmass]
    simpa using hd i

end FranklV22ShiftTwoAtomLift
#print axioms FranklV22ShiftTwoAtomLift.two_atom_lift
