import Suite.FKSComponentCharges
import Suite.FKSGroupGainStaticMargin

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 850000

theorem gain_component_rank_three_strict_fee (i : ℕ) (hi : 3 ≤ i) :
    (1/3+starSurcharge (i:ℝ))+componentSideFee i ≤ 5/7-1/42 := by
  by_cases h : i ≤ 4
  · interval_cases i <;> norm_num [componentSideFee,starSurcharge]
  · have h5 : (5:ℝ) ≤ (i:ℝ) := by exact_mod_cast (show 5 ≤ i by omega)
    have H := star_surcharge_anti (by norm_num : (2:ℝ) ≤ 5) h5
    have HH : starSurcharge (i:ℝ) ≤ 4/21 := H.trans (by norm_num [starSurcharge])
    rw [componentSideFee,if_neg h]
    linarith only [HH]

/-- For a cycle or a tree of at least eight vertices, the existing
finite covering-list bound leaves an explicit relative margin, not
just nonnegative surplus. The seventh-vertex exception enters only
if every real rank is two. -/
theorem gain_large_component_margin {F : Type} (verts : Finset F)
    (rank : F→ℕ) (ordinary : F→ℝ) (residual : ℝ) (links : ℕ)
    (hrank : ∀ f∈verts,2 ≤ rank f)
    (hord : ∀ f∈verts,ordinary f ≤ 1/3+starSurcharge (rank f:ℝ))
    (hres : residual ≤ ∑ f∈verts,componentSideFee (rank f))
    (hshape : verts.card ≤ links ∨
      (verts.card=links+1 ∧ (8 ≤ verts.card ∨
      (verts.card=7 ∧ ∃ z∈verts,3 ≤ rank z)))) :
    let ν := 2*(links:ℝ)-(verts.card:ℝ)
    ν/20000 ≤ ν-((∑ f∈verts,ordinary f)+residual) := by
  classical
  dsimp only
  have hPts (f : F) (hf : f∈verts) :
      ordinary f+componentSideFee (rank f) ≤ 5/7 :=
    (add_le_add_right (hord f hf) _).trans (component_rank_fee_bound _ (hrank f hf))
  have Htot : (∑ f∈verts,ordinary f)+residual ≤ (5/7:ℝ)*verts.card := by
    calc
      _  ≤  ∑ f∈verts,(ordinary f+componentSideFee (rank f)) := by
        rw [Finset.sum_add_distrib]
        linarith only [hres]
      _  ≤  ∑ _f∈verts,(5/7:ℝ) := Finset.sum_le_sum hPts
      _ = _ := by simp [nsmul_eq_mul]; ring
  rcases hshape with H|⟨H,Hsize|⟨Hsize,z,hz,hzR⟩⟩
  · have H' : (verts.card:ℝ) ≤ links := by exact_mod_cast H
    have HV : 0 ≤ (verts.card:ℝ) := by positivity
    linarith only [Htot,H',HV]
  · have H' : (verts.card:ℝ)=(links:ℝ)+1 := by exact_mod_cast H
    have HV : 8 ≤ (verts.card:ℝ) := by exact_mod_cast Hsize
    linarith only [Htot,H',HV]
  · have H' : (verts.card:ℝ)=(links:ℝ)+1 := by exact_mod_cast H
    have HV : (verts.card:ℝ)=7 := by exact_mod_cast Hsize
    have HZ : ordinary z+componentSideFee (rank z) ≤ 5/7-1/42 :=
      (add_le_add_right (hord z hz) _).trans (gain_component_rank_three_strict_fee _ hzR)
    have Htail : (∑ f∈verts.erase z,(ordinary f+componentSideFee (rank f))) ≤ 
        ∑ _f∈verts.erase z,(5/7:ℝ) :=
      Finset.sum_le_sum (fun f hf=>hPts f (Finset.mem_of_mem_erase hf))
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hz,Hsize] at Htail
    have HS := Finset.sum_erase_add verts (fun f=>ordinary f+componentSideFee (rank f)) hz
    have Hcost : (∑ f∈verts,ordinary f)+residual≤(∑ f∈verts.erase z,(ordinary f+componentSideFee (rank f)))+
        (ordinary z+componentSideFee (rank z)) := by
      change (∑ f∈verts.erase z,(ordinary f+componentSideFee (rank f)))+
        (ordinary z+componentSideFee (rank z))=∑ f∈verts,(ordinary f+componentSideFee (rank f)) at HS
      rw [HS,Finset.sum_add_distrib]
      linarith only [hres]
    norm_num at Htail
    linarith only [H',HV,HZ,Htail,Hcost]

#print axioms gain_large_component_margin
end
end FKS
