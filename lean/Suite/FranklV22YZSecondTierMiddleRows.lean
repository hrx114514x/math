import Suite.FranklV22YZAdaptiveSecondTier
namespace FranklV22YZSecondTierMiddleRows
open Set FranklV22YZSecondTierPlaneSigns FranklV22YZAdaptiveSecondTier FranklV22YZSecondTierBreakpoints
def fastIndices : List ℕ := [27,28,29,30,31,32,33,39,40,41,42,43,44,45,46,47,48,49,50,51,62,63,64,107,108,109,110,127,128,132]
def fastPlanes : List Plane :=
  ((officialPackedRows.zipIdx).filter (fun p => fastIndices.contains p.2)).map Prod.fst
theorem fast_count : fastPlanes.length=30 := by native_decide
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
end FranklV22YZSecondTierMiddleRows
#print axioms FranklV22YZSecondTierMiddleRows.fast_planes_real
