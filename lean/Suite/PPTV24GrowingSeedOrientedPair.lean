import Suite.PPTV24GrowingSeedHzeroLabeledPath
import Suite.PPTV24GrowingSeedPivotRenormalize
namespace LeanSuite.PPTSlot
noncomputable section
set_option maxHeartbeats 1300000
variable {B : Type} [Fintype B] [LinearOrder B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)

def seedOrientedHzeroPair (d s : B→ℂ) (i j : B) : E :=
  let t := -(d i+d j)
  (0,d i*d j,t,Pi.single i 1+Pi.single j (-(t-s i)/(t-s j)))

theorem seed_oriented_hzero_pair_pivot_nonzero (d s : B→ℂ) (i j : B) (ij : i≠j)
    (di : -(d i+d j)≠s i) (dj : -(d i+d j)≠s j) :
    (seedOrientedHzeroPair d s i j).2.2.2 j≠0 := by
  simp only [seedOrientedHzeroPair,Pi.add_apply,Pi.single_eq_of_ne ij.symm,Pi.single_eq_same,zero_add]
  exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr di)) (sub_ne_zero.mpr dj)

theorem seed_oriented_hzero_pair_pivot_swap (d s : B→ℂ) (i j : B) (ij : i≠j)
    (di : -(d i+d j)≠s i) (dj : -(d i+d j)≠s j) :
    seedPivotRenormalize j (seedOrientedHzeroPair d s i j)=seedOrientedHzeroPair d s j i := by
  let t := -(d i+d j)
  let a := -(t-s i)/(t-s j)
  let b := -(t-s j)/(t-s i)
  have nz : a≠0 := div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr di)) (sub_ne_zero.mpr dj)
  have ab : a⁻¹=b := by
    change (-(t-s i)/(t-s j))⁻¹=-(t-s j)/(t-s i)
    rw [inv_div,div_neg,neg_div]
  have pj : (seedOrientedHzeroPair d s i j).2.2.2 j=a := by
    simp [a,t,seedOrientedHzeroPair,Pi.single_apply,Ne.symm ij]
  refine Prod.ext rfl (Prod.ext (mul_comm _ _) (Prod.ext (by simp [seedOrientedHzeroPair,seedPivotRenormalize,add_comm]) ?_))
  funext k
  change ((seedOrientedHzeroPair d s i j).2.2.2 j)⁻¹ *
    ((Pi.single i (1:ℂ)+Pi.single j a):B→ℂ) k =
      ((Pi.single j (1:ℂ)+Pi.single i (-(-(d j+d i)-s j)/(-(d j+d i)-s i))):B→ℂ) k
  rw [pj,add_comm (d j) (d i)]
  change a⁻¹*((Pi.single i (1:ℂ)+Pi.single j a):B→ℂ) k=((Pi.single j (1:ℂ)+Pi.single i b):B→ℂ) k
  by_cases ki : k=i
  · subst k
    simp [Pi.single_apply,ij,ab]
  · by_cases kj : k=j
    · subst k
      simp [Pi.single_apply,ki,inv_mul_cancel₀ nz]
    · simp [Pi.single_apply,ki,kj]

theorem seed_hzero_ij_label_orient_pivot (d : B→ℝ) (dp : ∀ k,0<d k) (i j : B) (ij : i≠j)
    (w : ℂ) (ok : w∉seedHzeroBadSet d i) :
    let P := seedHzeroLabeledLift d i (Sym2.mk (i,j)) w
    P.2.2.2 i≠0 ∧ seedPivotRenormalize i P=seedOrientedHzeroPair (fun b=>(d b:ℂ)) (seedHzeroMove d i w) i j := by
  dsimp only
  let D : B→ℂ := fun b=>d b
  let S := seedHzeroMove d i w
  by_cases le : i≤j
  · have low : seedSymInf (Sym2.mk (i,j))=i := min_eq_left le
    have high : seedSymSup (Sym2.mk (i,j))=j := max_eq_right le
    have ex : seedHzeroLabeledLift d i (Sym2.mk (i,j)) w=seedOrientedHzeroPair D S i j := by
      simp only [seedHzeroLabeledLift,low,high,if_neg ij,seedOrientedHzeroPair,D,S]
    rw [ex]
    have eh : (seedOrientedHzeroPair D S i j).2.2.2 i=1 := by
      simp [seedOrientedHzeroPair,Pi.single_apply,ij]
    refine ⟨by rw [eh]; exact one_ne_zero,?_⟩
    simp only [seedPivotRenormalize,eh,inv_one,one_smul]
    rfl
  · have jl : j ≤ i := le_of_not_ge le
    have low : seedSymInf (Sym2.mk (i,j))=j := min_eq_right jl
    have high : seedSymSup (Sym2.mk (i,j))=i := max_eq_left jl
    have ex : seedHzeroLabeledLift d i (Sym2.mk (i,j)) w=seedOrientedHzeroPair D S j i := by
      simp only [seedHzeroLabeledLift,low,high,if_neg ij.symm,seedOrientedHzeroPair,D,S]
    rw [ex]
    have hi : -(D j+D i)≠S i := by
      rw [add_comm]
      intro e
      apply ok
      exact ⟨j,ij.symm,by simpa [D,S,seedHzeroMove] using e⟩
    have hj : -(D j+D i)≠S j := by
      rw [show S j=(d j:ℂ) by simp [S,seedHzeroMove,Function.update_of_ne ij.symm]]
      intro e
      change -((d j:ℂ)+d i)=(d j:ℂ) at e
      have L : -(d j+d i)=d j := by exact_mod_cast e
      linarith [dp i,dp j]
    exact ⟨seed_oriented_hzero_pair_pivot_nonzero D S j i ij.symm hj hi,
      seed_oriented_hzero_pair_pivot_swap D S j i ij.symm hj hi⟩

#print axioms seed_oriented_hzero_pair_pivot_swap
#print axioms seed_hzero_ij_label_orient_pivot
end
end LeanSuite.PPTSlot
