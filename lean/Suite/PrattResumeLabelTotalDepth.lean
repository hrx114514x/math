import Suite.PrattResumeLabelDepthFourier
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1600000

def prattLabelTotalDepth (p : ℕ) : ℕ :=
  ∑ w∈prattDownWords p,w.length

def prattLabelMeanVertexDepth (p : ℕ) : ℝ :=
  (prattLabelTotalDepth p:ℝ)/(vertices p:ℝ)

theorem pratt_label_total_depth_recursion (p : ℕ) (hp : 2<p) :
    prattLabelTotalDepth p=∑ q∈children p,(prattLabelTotalDepth q+vertices q) := by
  unfold prattLabelTotalDepth
  rw [prattDownWords_step p hp,Finset.sum_insert]
  · simp only [List.length_nil,zero_add]
    rw [Finset.sum_biUnion]
    · conv_rhs => rw [←Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.sum_image (fun a _ b _ h=>(List.cons.inj h).2)]
      simp only [List.length_cons,←Nat.add_one,Finset.sum_add_distrib,Finset.sum_const,
        nsmul_eq_mul,Nat.mul_one,pratt_down_words_card]
      rfl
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

theorem pratt_label_mean_depth_bound_by_any_path_max (p J : ℕ)
    (hJ : ∀ w∈prattDownWords p,w.length≤J) :
    prattLabelMeanVertexDepth p≤J := by
  have hV : 0<(vertices p:ℝ) := by
    rw [←pratt_down_words_card]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨[],(pratt_down_words_mem p []).mpr trivial⟩)
  unfold prattLabelMeanVertexDepth prattLabelTotalDepth
  apply (div_le_iff₀ hV).mpr
  have hh : (∑ w∈prattDownWords p,w.length)≤J*vertices p := by
    refine (Finset.sum_le_sum hJ).trans_eq ?_
    simp [pratt_down_words_card,mul_comm]
  exact_mod_cast hh

#print axioms pratt_label_total_depth_recursion
#print axioms pratt_label_mean_depth_bound_by_any_path_max
end
end Pratt
