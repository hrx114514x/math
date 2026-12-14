import Suite.FranklV10ShiftMesh
import Suite.FranklV22ShiftRounding

namespace FranklV22ShiftMeshCell
open Finset FranklV10ShiftMesh FranklV22ShiftRounding

noncomputable def z (i : ℕ) : ℝ := (mesh i : ℝ)

theorem cell_order (i : ℕ) (hi : i<68) : z i<z (i+1) := by
  unfold z
  exact_mod_cast (all_mesh_intervals ⟨i,hi⟩).1

theorem cell_bound (i : ℕ) (hi : i≤68) : 0≤z i ∧ z i≤1 := by
  have ho : z 0=0 := by simp [z,mesh_endpoints.1]
  have h1 : z 68=1 := by simp [z,mesh_endpoints.2]
  have hmono {a b : ℕ} (hab : a≤b) (hb : b≤68) : z a≤z b := by
    induction b with
    | zero =>
      have he : a=0 := by omega
      exact he ▸ le_rfl
    | succ b ih =>
      by_cases he : a=b+1
      · rw [he]
      · apply (ih (by omega) (by omega)).trans (cell_order b (by omega)).le
  exact ⟨ho ▸ hmono (Nat.zero_le i) hi,h1 ▸ hmono hi le_rfl⟩

/-- Every probability parameter belongs to an actual adjacent mesh cell. -/
theorem exists_cell (x : ℝ) (hx : 0≤x) (hx1 : x≤1) :
    ∃ i, i<68 ∧ z i≤x ∧ x≤z (i+1) := by
  have h1 : z 68=1 := by simp [z,mesh_endpoints.2]
  have he : ∃ i : ℕ, i<68 ∧ x≤z (i+1) := ⟨67,by norm_num,h1 ▸ hx1⟩
  refine ⟨Nat.find he,(Nat.find_spec he).1,?_,(Nat.find_spec he).2⟩
  rcases h : Nat.find he with _ | i
  · simpa [z,mesh_endpoints.1] using hx
  · by_contra hn
    have hi : i<68 := by
      have hh := (Nat.find_spec he).1
      rw [h] at hh
      omega
    have hf := Nat.find_min' he (m:=i) ⟨hi,(lt_of_not_ge hn).le⟩
    omega

/-- Two-node barycentric rounding coefficients in the selected cell. -/
theorem exists_cell_weights (x : ℝ) (hx : 0≤x) (hx1 : x≤1) :
    ∃ i u v, i<68 ∧ 0≤u ∧ 0≤v ∧ u+v=1 ∧ u*z i+v*z (i+1)=x := by
  obtain ⟨i,hi,hlo,hhi⟩ := exists_cell x hx hx1
  have hp := sub_pos.mpr (cell_order i hi)
  refine ⟨i,(z (i+1)-x)/(z (i+1)-z i),(x-z i)/(z (i+1)-z i),hi,
    div_nonneg (sub_nonneg.mpr hhi) hp.le,div_nonneg (sub_nonneg.mpr hlo) hp.le,?_,?_⟩
  · field_simp [hp.ne']
  · field_simp [hp.ne']
    ring

end FranklV22ShiftMeshCell
#print axioms FranklV22ShiftMeshCell.exists_cell_weights
