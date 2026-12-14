import Suite.PrattResumeAttachExactGroup
import Suite.PrattResumeAttachHugeMain

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1600000
theorem pratt_attach_huge_block_embed (M q j : ℕ) (Q : Finset (ℕ×List ℕ)) (H : Finset ℕ)
    (τ : ℝ) (hτ : 0≤τ) (hq : 0<q)
    (hQ : ∀ z∈Q, M<z.1 ∧ z.1≤2*M ∧ z.2.length=j ∧
       (∀ a∈z.2,a∈H) ∧ (∀ a∈z.2,2≤a) ∧
       ∀ i ≤ z.2.length,(readPrimePath (z.1*q+1) (z.2.take i)).Prime) :
    ∑ z∈Q,prattAttachTrueWeight q τ (z.1::z.2) ≤
    ∑ f : Fin j → {m // m∈H}, (∏ i,τ/((f i).val:ℝ))*prattAttachmentHugeWordMass M q (prattAttachmentWord f) := by
  classical
  let f (z : {z // z∈Q}) (i : Fin j) : {m // m∈H} :=
    ⟨z.val.2[i.val]'(by rw [(hQ z.val z.property).2.2.1]; exact i.isLt),
      (hQ z.val z.property).2.2.2.1 _ (List.getElem_mem _)⟩
  let g (z : {z // z∈Q}) := (f z,z.val.1-(M+1))
  have fword (z : {z // z∈Q}) : prattAttachmentWord (f z)=z.val.2 := by
    unfold prattAttachmentWord
    apply List.ext_getElem
    · simpa using (hQ z.val z.property).2.2.1.symm
    · intro n h₁ h₂
      simp [f]
  have gx (z : {z // z∈Q}) : M+1+(g z).2=z.val.1 := by
    have H := (hQ z.val z.property).1
    change M+1+(z.val.1-(M+1))=_
    omega
  have gi : Function.Injective g := by
    intro a b e
    apply Subtype.ext
    apply Prod.ext
    · rw [←gx a,←gx b,e]
    · rw [←fword a,←fword b,show f a=f b from congrArg Prod.fst e]
  let F : ((Fin j→{m//m∈H})×ℕ)→ℝ := fun z=>
    if ∀ i : Fin ((prattAttachmentWord z.1).length+1),
      (readPrimePath ((M+1+z.2)*q+1) ((prattAttachmentWord z.1).take i)).Prime then
      (∏ i,τ/((z.1 i).val:ℝ))*(1/((M+1+z.2:ℕ):ℝ)) else 0
  let T := (Finset.univ : Finset (Fin j→{m//m∈H})) ×ˢ Finset.range M
  have hsub : Q.attach.image g⊆T := by
    intro z hz
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hz
    have HA := hQ a.val a.property
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (by change a.val.1-(M+1)<M; omega)⟩
  have hF (z : {z // z∈Q}) : prattAttachTrueWeight q τ (z.val.1::z.val.2)≤F (g z) := by
    have Hprime (i : Fin ((prattAttachmentWord (f z)).length+1)) :
        (readPrimePath ((M+1+(g z).2)*q+1) ((prattAttachmentWord (f z)).take i)).Prime := by
      have HH : i.val < (prattAttachmentWord (f z)).length+1 := i.isLt
      have HE := congrArg List.length (fword z)
      have HP := (hQ z.val z.property).2.2.2.2.2 i.val (by omega)
      have HT := congrArg (List.take i.val) (fword z)
      rw [gx z]
      exact HT.symm ▸ HP
    unfold F
    change _ ≤ (if _ then (∏ i,τ/(((f z) i).val:ℝ))*(1/((M+1+(g z).2:ℕ):ℝ)) else 0)
    rw [if_pos Hprime,gx z]
    have HH := primePath_harmonic_weight z.val.2 (z.val.1*q+1) (by omega) (hQ z.val z.property).2.2.2.2.1 τ hτ
    have HW : (z.val.2.map (fun m : ℕ=>τ/(m:ℝ))).prod = ∏ i,τ/(((f z) i).val:ℝ) := by
      rw [←fword z]
      unfold prattAttachmentWord
      rw [List.map_ofFn,List.prod_ofFn]
      rfl
    rw [HW] at HH
    exact (mul_le_mul_of_nonneg_left HH (by positivity : 0≤(1:ℝ)/(z.val.1:ℝ))).trans_eq (mul_comm _ _)
  have hTarget : ∑ z∈T,F z =
      ∑ f : Fin j → {m // m∈H}, (∏ i,τ/((f i).val:ℝ))*prattAttachmentHugeWordMass M q (prattAttachmentWord f) := by
    unfold T
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro f _
    rw [prattAttachmentHugeWordMass,Finset.mul_sum,Finset.sum_filter]
  calc
    _ = ∑ z∈Q.attach,prattAttachTrueWeight q τ (z.val.1::z.val.2) := (Finset.sum_attach _ _).symm
    _ ≤ ∑ z∈Q.attach,F (g z) := Finset.sum_le_sum (fun z _=>hF z)
    _ = ∑ z∈Q.attach.image g,F z := (Finset.sum_image (fun a _ b _ e=>gi e)).symm
    _ ≤ ∑ z∈T,F z := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by unfold F; split_ifs <;> positivity)
    _ = _ := hTarget

#print axioms pratt_attach_huge_block_embed
end
end Pratt
