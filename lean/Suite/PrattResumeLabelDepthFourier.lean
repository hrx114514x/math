import Suite.PrattResumeLabelAncestors
import Suite.PrattResumeLabelMarkovWordCost
import Mathlib.Data.Complex.Basic
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000

def prattLabelDepthOccurrences (p j q : ℕ) : Finset (List ℕ) :=
  (prattOccurrences p q).filter (fun w=>w.length=j)

def prattLabelDepthGenerating (z : ℂ) (g : ℕ→ℝ) (p : ℕ) : ℂ :=
  ∑ w∈prattDownWords p,z^w.length*(g (w.getLastD p):ℂ)

theorem pratt_label_desc_terminal_prime {p : ℕ} (hp : p.Prime) (w : List ℕ)
    (hw : prattDescWord p w) : (w.getLastD p).Prime := by
  induction w generalizing p with
  | nil => exact hp
  | cons n w ih =>
    have h := ih (child_prime hw.1) hw.2
    cases w <;> simpa using h

theorem pratt_label_depth_generating_recursion (z : ℂ) (g : ℕ→ℝ) {p : ℕ} (hp : 2<p) :
    prattLabelDepthGenerating z g p = (g p:ℂ)+z*(∑ q∈children p,prattLabelDepthGenerating z g q) := by
  unfold prattLabelDepthGenerating
  rw [prattDownWords_step p hp,Finset.sum_insert]
  · simp only [List.length_nil,pow_zero,List.getLastD_nil,one_mul]
    congr 1
    rw [Finset.sum_biUnion]
    · rw [Finset.mul_sum]
      conv_rhs => rw [←Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.sum_image (fun a _ b _ h=>(List.cons.inj h).2),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      change z^((q.val::w).length)*_ = z*(z^w.length*_)
      rw [List.length_cons,pow_succ]
      have hw' : (q.val::w).getLastD p=w.getLastD q.val := by cases w <;> rfl
      rw [hw']
      ring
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

theorem pratt_label_depth_generating_bound (z : ℂ) (hz : ‖z‖≤1) (g : ℕ→ℝ)
    (hg : ∀ q,q.Prime→|g q|≤1) (p : ℕ) (hp : p.Prime) :
    ‖prattLabelDepthGenerating z g p‖≤(vertices p:ℝ) := by
  unfold prattLabelDepthGenerating
  calc
    _ ≤ ∑ w∈prattDownWords p,‖z^w.length*(g (w.getLastD p):ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _w∈prattDownWords p,(1:ℝ) := by
      apply Finset.sum_le_sum
      intro w hw
      have H := pratt_label_desc_terminal_prime hp w ((pratt_down_words_mem p w).mp hw)
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hz) (hg _ H) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    _ = _ := by simp [pratt_down_words_card]

theorem pratt_label_depth_generating_label_fiber (z : ℂ) (g : ℕ→ℝ) (p : ℕ) :
    let S := (prattDownWords p).image (fun w=>(w.length,w.getLastD p))
    prattLabelDepthGenerating z g p =
      ∑ a∈S,((prattLabelDepthOccurrences p a.1 a.2).card:ℂ)*z^a.1*(g a.2:ℂ) := by
  dsimp only
  let W := prattDownWords p
  let f (w : List ℕ) := (w.length,w.getLastD p)
  let S := W.image f
  have hMap : ∀ w∈W,f w∈S := fun w hw=>Finset.mem_image_of_mem f hw
  change (∑ w∈W,z^w.length*(g (w.getLastD p):ℂ))=∑ a∈S,_
  rw [←Finset.sum_fiberwise_of_maps_to hMap]
  apply Finset.sum_congr rfl
  intro a ha
  have hEq : W.filter (fun w=>f w=a)=prattLabelDepthOccurrences p a.1 a.2 := by
    obtain ⟨j,q⟩:=a
    ext w
    simp only [Prod.fst,Prod.snd]
    simp only [Finset.mem_filter,prattLabelDepthOccurrences,prattOccurrences,f,Prod.mk.injEq]
    tauto
  have hC : (∑ w∈W.filter (fun w=>f w=a),z^w.length*(g (w.getLastD p):ℂ))=
      ∑ _w∈W.filter (fun w=>f w=a),z^a.1*(g a.2:ℂ) := by
    apply Finset.sum_congr rfl
    intro w hw
    have H : (w.length,w.getLastD p)=a := (Finset.mem_filter.mp hw).2
    have H₁ : w.length=a.1 := congrArg Prod.fst H
    have H₂ : w.getLastD p=a.2 := congrArg Prod.snd H
    rw [H₁,H₂]
  rw [hC,hEq,Finset.sum_const,nsmul_eq_mul]
  ring

#print axioms pratt_label_depth_generating_recursion
#print axioms pratt_label_depth_generating_bound
#print axioms pratt_label_depth_generating_label_fiber
end
end Pratt
