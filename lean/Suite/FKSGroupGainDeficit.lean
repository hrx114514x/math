import Suite.FKSGroupGainBlockerMoment

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainCovered (H : Finset E) (C : Finset E→E→Finset E) (s : Finset E) : Finset E :=
  (s∩H).biUnion (C s)

def gainOmitted (H : Finset E) (C : Finset E→E→Finset E)
    (p : Finset E→ℝ) : ℝ :=
  ∑ s,p s*(∑ e∈H\gainCovered H C s,marginal p e)

theorem gain_gap_piece_mass (ed : E→Finset V) (Q : Finset E) (y z : E→ℝ)
    (c ω : ℝ) (hc : 0<c) (hω0 : 0≤ω) (hω : ω≤c/2)
    (hz : ∀ e∈Q,0≤z e) (hy : ∀ e∈Q,0≤y e)
    (ht : ∀ e∈Q,z e≤(1+ω/((ed e).card:ℝ)^3)*y e)
    (k : ℕ) (hk : 1≤k) (hkQ : ∀ e∈Q,k≤(ed e).card)
    (hGap : (∑ e∈Q,y e)≤1-c/(k:ℝ)^3) :
    (∑ e∈Q,z e)≤1-c/(2*(k:ℝ)^3) ∧
      (∑ e∈Q,z e/((ed e).card:ℝ)^3)≤(2/c)*(1-∑ e∈Q,z e) := by
  classical
  have hkR : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hk3 : 0<(k:ℝ)^3 := pow_pos hkR _
  have hDen (e : E) (he : e∈Q) : (k:ℝ)^3≤((ed e).card:ℝ)^3 := by
    exact_mod_cast (Nat.pow_le_pow_left (hkQ e he) 3)
  have HY : (∑ e∈Q,y e)≤1 := hGap.trans (by linarith only [div_nonneg hc.le hk3.le])
  have HZ : (∑ e∈Q,z e)≤(1+ω/(k:ℝ)^3)*(∑ e∈Q,y e) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    have Hd := div_le_div_of_nonneg_left hω0 hk3 (hDen e he)
    exact (ht e he).trans (mul_le_mul_of_nonneg_right (add_le_add_left Hd _) (hy e he))
  have HH : ω/(k:ℝ)^3*(∑ e∈Q,y e)≤ω/(k:ℝ)^3 := by
    simpa using mul_le_mul_of_nonneg_left HY (div_nonneg hω0 hk3.le)
  have Hωk : ω/(k:ℝ)^3≤(c/2)/(k:ℝ)^3 := div_le_div_of_nonneg_right hω hk3.le
  have Hcalc : c/(k:ℝ)^3-(c/2)/(k:ℝ)^3=c/(2*(k:ℝ)^3) := by
    field_simp
    <;> ring
  have Hbound : (∑ e∈Q,z e)≤1-c/(2*(k:ℝ)^3) := by
    rw [← Hcalc]
    rw [add_mul,one_mul] at HZ
    linarith only [HZ,HH,Hωk,hGap]
  refine ⟨Hbound,?_⟩
  have Hcap : (∑ e∈Q,z e)≤1 := Hbound.trans (by linarith only [div_nonneg hc.le (by positivity : 0≤2*(k:ℝ)^3)])
  have HB : (∑ e∈Q,z e/((ed e).card:ℝ)^3)≤(∑ e∈Q,z e)/(k:ℝ)^3 := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun e he => div_le_div_of_nonneg_left (hz e he) hk3 (hDen e he))
  have hInv : (2/c)*(c/(2*(k:ℝ)^3))=1/(k:ℝ)^3 := by field_simp
  calc
    _ ≤ (1:ℝ)/(k:ℝ)^3 := HB.trans (div_le_div_of_nonneg_right Hcap hk3.le)
    _ ≤ _ := by
      rw [← hInv]
      exact mul_le_mul_of_nonneg_left (by linarith only [Hbound]) (by positivity)

/-- Exact double-counting, not just an upper bound: deficiencies
of the disjoint clean parts are exactly the omitted marginal mass. -/
theorem gain_omitted_eq_expected_deficit (H : Finset E) (C : Finset E→E→Finset E) (p : Finset E→ℝ)
    (hp : ∑ s,p s=1)
    (hSub : ∀ s f,f∈s∩H→C s f⊆H)
    (hDis : ∀ s,Set.PairwiseDisjoint (↑(s∩H) : Set E) (C s)) :
    gainOmitted H C p =
      ∑ s,p s*(∑ f∈s∩H,(1-∑ e∈C s f,marginal p e)) := by
  classical
  let z := marginal p
  have Hcap (s : Finset E) : gainCovered H C s⊆H := by
    intro e he
    obtain ⟨f,hf,hfe⟩ := Finset.mem_biUnion.mp he
    exact hSub s f hf hfe
  have Hsplit (s : Finset E) : (∑ e∈H\gainCovered H C s,z e)=
      (∑ e∈H,z e)-(∑ f∈s∩H,∑ e∈C s f,z e) := by
    have HS := Finset.sum_sdiff (f:=z) (Hcap s)
    rw [gainCovered,Finset.sum_biUnion (hDis s)] at HS
    exact eq_sub_iff_add_eq.mpr HS
  unfold gainOmitted
  change (∑ s,p s*(∑ e∈H\gainCovered H C s,z e))=_
  simp_rw [Hsplit,Finset.sum_sub_distrib,mul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,hp,one_mul]
  have HM := gain_sum_marginal_selected H p (fun _ => (1:ℝ))
  simp only [mul_one] at HM
  rw [HM]

/-- First inequality of (D): the true high rank-weighted moment is
charged to the uncovered marginal mass through the clique deficits. -/
theorem gain_G_le_omitted_of_piece_gap (ed : E→Finset V) (H : Finset E) (C : Finset E→E→Finset E)
    (p : Finset E→ℝ) (c : ℝ) (hc : 0<c)
    (hp : ∀ s,0≤p s) (hP : ∑ s,p s=1)
    (hr : ∀ e∈H,1≤(ed e).card)
    (hSub : ∀ s f,f∈s∩H→C s f⊆H)
    (hDis : ∀ s,Set.PairwiseDisjoint (↑(s∩H) : Set E) (C s))
    (hGap : ∀ s,0<p s→∀ f∈s∩H,
      (∑ e∈C s f,marginal p e/((ed e).card:ℝ)^3)≤
        (2/c)*(1-∑ e∈C s f,marginal p e)) :
    gainHighMoment ed H (marginal p)≤(1+2/c)*gainOmitted H C p := by
  classical
  let z := marginal p
  let a (e : E) := z e/((ed e).card:ℝ)^3
  have hz (e : E) : 0≤z e := by
    unfold z marginal
    exact Finset.sum_nonneg (fun s _ => by split <;> simp [hp])
  have Hcap (s : Finset E) : gainCovered H C s⊆H := by
    intro e he
    obtain ⟨f,hf,hfe⟩ := Finset.mem_biUnion.mp he
    exact hSub s f hf hfe
  have hCap (e : E) (he : e∈H) : a e≤z e := by
    have HK : (1:ℝ)≤(ed e).card := by exact_mod_cast hr e he
    have Hp : (1:ℝ)≤((ed e).card:ℝ)^3 := one_le_pow₀ HK
    exact (div_le_iff₀ (lt_of_lt_of_le one_pos Hp)).mpr
      (by simpa using mul_le_mul_of_nonneg_left Hp (hz e))
  have Hs (s : Finset E) (hs : 0<p s) :
      (∑ e∈H,a e)≤(∑ e∈H\gainCovered H C s,z e)+
        (2/c)*(∑ f∈s∩H,(1-∑ e∈C s f,z e)) := by
    have HT := Finset.sum_sdiff (f:=a) (Hcap s)
    rw [gainCovered,Finset.sum_biUnion (hDis s)] at HT
    rw [← HT,Finset.mul_sum]
    apply add_le_add
    · exact Finset.sum_le_sum (fun e he => hCap e (Finset.mem_sdiff.mp he).1)
    · exact Finset.sum_le_sum (fun f hf => hGap s hs f hf)
  have HH : (∑ s,p s*(∑ e∈H,a e))≤
      ∑ s,p s*((∑ e∈H\gainCovered H C s,z e)+
        (2/c)*(∑ f∈s∩H,(1-∑ e∈C s f,z e))) := by
    apply Finset.sum_le_sum
    intro s _
    by_cases hs : 0<p s
    · exact mul_le_mul_of_nonneg_left (Hs s hs) (hp s)
    · simp [le_antisymm (le_of_not_gt hs) (hp s)]
  rw [← Finset.sum_mul,hP,one_mul] at HH
  simp only [mul_add,Finset.sum_add_distrib] at HH
  have HB : (∑ s,p s*((2/c)*(∑ f∈s∩H,(1-∑ e∈C s f,z e))))=
      (2/c)*(∑ s,p s*(∑ f∈s∩H,(1-∑ e∈C s f,z e))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [HB,← gain_omitted_eq_expected_deficit H C p hP hSub hDis] at HH
  change gainHighMoment ed H (marginal p)≤_
  simpa only [add_mul,one_mul] using HH

#print axioms gain_gap_piece_mass
#print axioms gain_G_le_omitted_of_piece_gap
end
end FKS
