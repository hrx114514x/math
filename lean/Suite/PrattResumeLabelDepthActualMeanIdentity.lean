import Suite.PrattResumeLabelDepthFourier
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 900000

/-- Literal sum of depths, including every repeated occurrence by its word. -/
def prattLabelDepthPathLength (p : ℕ) : ℕ := ∑ w∈prattDownWords p,w.length

def prattLabelAverageDepth (p : ℕ) : ℝ := (prattLabelDepthPathLength p:ℝ)/(vertices p:ℝ)

def prattLabelCenteredDepth (p : ℕ) : ℝ :=
  prattLabelAverageDepth p-Real.log (Real.log (p:ℝ))

theorem pratt_label_depth_path_length_recursion {p : ℕ} (hp : 2<p) :
    prattLabelDepthPathLength p=
      (∑ q∈children p,prattLabelDepthPathLength q)+vertices p-1 := by
  have h:
      prattLabelDepthPathLength p=
        ∑ q∈children p,(prattLabelDepthPathLength q+vertices q) := by
    unfold prattLabelDepthPathLength
    rw [prattDownWords_step p hp,Finset.sum_insert]
    · simp only [List.length_nil,zero_add]
      rw [Finset.sum_biUnion]
      · conv_rhs => rw [←Finset.sum_attach]
        apply Finset.sum_congr rfl
        intro q hq
        rw [Finset.sum_image (fun a _ b _ h=>(List.cons.inj h).2)]
        simp only [List.length_cons,Finset.sum_add_distrib,Finset.sum_const,
          nsmul_eq_mul,mul_one,pratt_down_words_card,Nat.cast_id]
      · intro a _ b _ h
        apply Finset.disjoint_left.mpr
        intro w hw hw'
        obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hw
        obtain ⟨v,_,E⟩:=Finset.mem_image.mp hw'
        exact h (Subtype.ext (List.cons.inj E).1.symm)
    · intro he
      obtain ⟨q,_,hq⟩:=Finset.mem_biUnion.mp he
      obtain ⟨w,_,hw⟩:=Finset.mem_image.mp hq
      cases hw
  rw [h,Finset.sum_add_distrib]
  have hv := vertices_step hp
  omega

#print axioms pratt_label_depth_path_length_recursion
end
