import Suite.FranklV22ShiftMeshCell
import Suite.FranklV22ShiftInteriorError
import Suite.FranklV22ShiftEndpointError

namespace FranklV22ShiftMeshEntropy
open Real Set FranklV22ShiftMeshCell FranklV10ShiftMesh
open FranklV22ShiftInteriorError FranklV22ShiftEndpointError

theorem end_symmetry {a u v : ℝ} (ha : 0<a) (ha1 : a<1)
    (hu : 0≤u) (hv : 0≤v) (huv : u+v=1) :
    binEntropy (u*a+v*1) - (u*binEntropy a+v*binEntropy 1) ≤
       (1-a)/2+(1-a)^2/(8*(1-(1-a))) := by
  have hh := endpoint_error (sub_pos.mpr ha1) (by linarith : 1-a<1) hv hu (by linarith : v+u=1)
  rw [←binEntropy_one_sub (u*a+v*1)]
  have he : 1-(u*a+v*1)=u*(1-a) := by linarith only [huv]
  rw [he]
  simpa only [binEntropy_zero,binEntropy_one,binEntropy_one_sub,mul_zero,zero_add,add_zero] using hh

theorem all_cells_entropy_error (i : ℕ) (hi : i<68)
    {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (huv : u+v=1) :
    binEntropy (u*z i+v*z (i+1)) -
      (u*binEntropy (z i)+v*binEntropy (z (i+1))) ≤ (45:ℝ)/100000 := by
  have hnum : ((meshError i : ℚ):ℝ)≤(45:ℝ)/100000 := by
    have hh : meshError i≤(45:ℚ)/100000 := (all_mesh_intervals ⟨i,hi⟩).2
    have hh' : ((meshError i : ℚ):ℝ) ≤ (((45:ℚ)/100000 : ℚ):ℝ) := Rat.cast_le.mpr hh
    simpa using hh'
  have h0 : z 0=0 := by simp [z,mesh_endpoints.1]
  have h68 : z 68=1 := by simp [z,mesh_endpoints.2]
  by_cases h_i : i=0
  · subst i
    have hp : 0<z (0+1) := h0 ▸ cell_order 0 hi
    have h1 : z (0+1)<1 := by norm_num [z,mesh]
    have hErr := endpoint_error hp h1 hu hv huv
    simp only [h0,mul_zero,zero_add] 
    apply hErr.trans
    unfold meshError at hnum
    simp only [true_or,if_true,mesh_endpoints.1,sub_zero] at hnum
    simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,z]
      using hnum
  by_cases h67 : i=67
  · subst i
    have hp : 0<z 67 := by norm_num [z,mesh]
    have h1 : z 67<1 := h68 ▸ cell_order 67 hi
    change _ ≤ _
    rw [show 67+1=68 by decide,h68]
    apply (end_symmetry hp h1 hu hv huv).trans
    unfold meshError at hnum
    simp only [true_or,or_true,if_true,mesh_endpoints.2] at hnum
    simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,z]
      using hnum
  have hp : 0<z i := by
    have hh := cell_order (i-1) (by omega)
    have he : i-1+1=i := by omega
    rw [he] at hh
    exact (cell_bound (i-1) (by omega)).1.trans_lt hh
  have h1 : z (i+1)<1 :=
    (cell_order (i+1) (by omega)).trans_le (cell_bound (i+1+1) (by omega)).2
  apply (binEntropy_interior_error hp (cell_order i hi) h1 hu hv huv).trans
  unfold meshError at hnum
  simp only [h_i,h67,or_self,if_false] at hnum
  simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat,
    Rat.cast_one,Rat.cast_min,z] using hnum

end FranklV22ShiftMeshEntropy
#print axioms FranklV22ShiftMeshEntropy.all_cells_entropy_error
