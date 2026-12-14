import Suite.FranklV22YZAdaptiveSecondTier
namespace FranklV22YZSecondTierFastRows
open Set FranklV22YZSecondTierPlaneSigns FranklV22YZAdaptiveSecondTier FranklV22YZSecondTierBreakpoints
def fastIndices : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,34,35,36,37,38,106,119,120,121,122,123,124,125,126,130]
def fastPlanes : List Plane :=
  ((officialPackedRows.zipIdx).filter (fun p => fastIndices.contains p.2)).map Prod.fst
theorem fast_count : fastPlanes.length=42 := by native_decide
set_option maxHeartbeats 0 in
theorem actual_fast_check : fastPlanes.all (allBandCertificates 30)=true := by native_decide
theorem fast_planes_real (p : Plane) (hp : p∈fastPlanes) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    (∃ t∈rowCuts p, (t:ℝ)=x ∧ (0.00000040:ℝ)<actualScore (coefficients p t) x) ∨
    (∃ l r : ℚ, (l,r)∈rowBands p ∧ (l:ℝ)≤x ∧ x≤(r:ℝ) ∧
      (0.00000040:ℝ)<actualScore (coefficients p ((l+r)/2)) x ∧
      ∀ t∈rowCuts p, ((t:ℝ)<x ↔ t<(l+r)/2) ∧ ((t:ℝ)≤x ↔ t≤(l+r)/2)) := by
  have hC := List.all_eq_true.mp actual_fast_check p hp
  apply entire_source_plane 30 p _ hC x hx
  unfold fastPlanes at hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  obtain ⟨o,i⟩ := z
  have H := List.mem_zipIdx (List.mem_filter.mp hz).1
  change o∈officialPackedRows
  rw [H.2.2]
  exact List.getElem_mem _
end FranklV22YZSecondTierFastRows
#print axioms FranklV22YZSecondTierFastRows.fast_planes_real
