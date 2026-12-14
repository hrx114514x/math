import Suite.FranklV22ShiftMeshEntropy

namespace FranklV22ShiftMeshTransition
open Real Finset FranklV22ShiftMeshCell FranklV22ShiftMeshEntropy FranklV22ShiftRounding

theorem can_round_on_exact_mesh (x : ℝ) (hx : 0≤x) (hx1 : x≤1) :
    ∃ w : Fin 69→ℝ, RoundsTo x (fun a : Fin 69 => z a) w ∧
        binEntropy x ≤ (∑ a : Fin 69,w a*binEntropy (z a))+0.00045 := by
  obtain ⟨i,u,v,hi,hu,hv,huv,hx'⟩ := exists_cell_weights x hx hx1
  let a : Fin 69 := ⟨i,by omega⟩
  let b : Fin 69 := ⟨i+1,by omega⟩
  let w : Fin 69→ℝ := Pi.single a u+Pi.single b v
  have ws (f : Fin 69→ℝ) : (∑ c,w c*f c)=u*f a+v*f b := by
    simp [w,Pi.add_apply,Pi.single_apply,add_mul,sum_add_distrib,ite_mul]
  refine ⟨w,⟨fun j => ?_,?_,?_⟩,?_⟩
  · apply add_nonneg <;> simp only [Pi.single_apply] <;> split_ifs
    all_goals first | assumption | exact le_rfl
  · have hh := ws (fun _ => 1)
    simp only [mul_one] at hh
    exact hh.trans huv
  · exact (ws (fun a => z a)).trans hx'
  · rw [ws,←hx']
    change binEntropy (u*z i+v*z (i+1)) ≤ _
    have hh := all_cells_entropy_error i hi hu hv huv
    change _ ≤ u*binEntropy (z i)+v*binEntropy (z (i+1))+0.00045
    linarith only [hh]

end FranklV22ShiftMeshTransition
#print axioms FranklV22ShiftMeshTransition.can_round_on_exact_mesh
