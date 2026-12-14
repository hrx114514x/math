import Suite.PrattResumeAttachHugeWord

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1300000

def prattAttachmentWord {j : ℕ} {H : Finset ℕ} (f : Fin j → {m // m∈H}) : List ℕ :=
  List.ofFn (fun i=>(f i).val)

def prattAttachmentHugeWordMass (M q : ℕ) (w : List ℕ) : ℝ :=
  ∑ x∈(Finset.range M).filter (fun x=>∀ i : Fin (w.length+1),
    (readPrimePath ((M+1+x)*q+1) (w.take i)).Prime), 1/((M+1+x:ℕ):ℝ)

/-- Exact harmonic weighting over all actual admissible continuation
    multiplier lists of a fixed length in a very large first dyad. -/
theorem pratt_attach_huge_word_mass (M q j : ℕ) (H : Finset ℕ) (τ : ℝ)
    (hq : 0<q) (hτ : 0≤τ) (hH : ∀ m∈H,0<m)
    (hM : Real.exp (10000+Real.exp 2)≤(M:ℝ))
    (hK : 100000*((j+1:ℕ):ℝ)*Real.log (Real.log (M:ℝ))≤Real.log (M:ℝ))
    (hCoeff : ∀ f : Fin j → {m // m∈H},∀ i : Fin j.succ,
      ((prattAttachmentFirstForm q (prattAttachmentWord f) i).1:ℝ)≤Real.exp ((Real.log (M:ℝ))^3) ∧
      ((prattAttachmentFirstForm q (prattAttachmentWord f) i).2:ℝ)≤Real.exp ((Real.log (M:ℝ))^3)) :
    let A := (((10000*Real.exp 12)*((j+1:ℕ):ℝ)*Real.log (Real.log (M:ℝ)))/(Real.log (M:ℝ)))
    ∑ f : Fin j → {m // m∈H}, (∏ i,τ/((f i).val:ℝ))*prattAttachmentHugeWordMass M q (prattAttachmentWord f)
      ≤ 2*A^(j+1)*(∑ m∈H,τ/(m:ℝ))^j := by
  classical
  dsimp only
  let A := (((10000*Real.exp 12)*((j+1:ℕ):ℝ)*Real.log (Real.log (M:ℝ)))/(Real.log (M:ℝ)))
  have hMp : 0<(M:ℝ) := (Real.exp_pos _).trans_le hM
  have Hword (f : Fin j → {m // m∈H}) :
      prattAttachmentHugeWordMass M q (prattAttachmentWord f)≤2*A^(j+1) := by
    let w := prattAttachmentWord f
    have hLen : w.length=j := by simp [w,prattAttachmentWord]
    have hw (m : ℕ) (hm : m∈w) : 0<m := by
      unfold w prattAttachmentWord at hm
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hm
      exact hH _ (f i).prop
    have hCoef (i : Fin (w.length+1)) :
        ((prattAttachmentFirstForm q w i).1:ℝ)≤Real.exp ((Real.log (M:ℝ))^3) ∧
        ((prattAttachmentFirstForm q w i).2:ℝ)≤Real.exp ((Real.log (M:ℝ))^3) :=
      hCoeff f ⟨i.val,by simpa [hLen] using i.isLt⟩
    have H := pratt_attach_huge_word_count M q w hq hw hM (by simpa [hLen] using hK) hCoef
    let E := (Finset.range M).filter (fun x=>∀ i : Fin (w.length+1),
      (readPrimePath ((M+1+x)*q+1) (w.take i)).Prime)
    change (E.card:ℝ) ≤ _ at H
    rw [hLen] at H
    change (∑ x∈E, 1/((M+1+x:ℕ):ℝ))≤_
    calc
      _ ≤ ∑ _x∈E,1/(M:ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        apply div_le_div_of_nonneg_left (by norm_num) hMp
        exact_mod_cast (show M≤M+1+x by omega)
      _ = (E.card:ℝ)*(1/(M:ℝ)) := by simp
      _ ≤ (2*(M:ℝ)*A^(j+1))*(1/(M:ℝ)) :=
        mul_le_mul_of_nonneg_right H (by positivity)
      _ = _ := by field_simp <;> ring
  calc
    _ ≤ ∑ f : Fin j → {m // m∈H},(∏ i,τ/((f i).val:ℝ))*(2*A^(j+1)) :=
      Finset.sum_le_sum (fun f _=>mul_le_mul_of_nonneg_left (Hword f)
        (Finset.prod_nonneg (fun i _=>div_nonneg hτ (by positivity))))
    _ = 2*A^(j+1)*(∑ f : Fin j → {m // m∈H},∏ i,τ/((f i).val:ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _=>by ring)
    _ = _ := by
      rw [← Fintype.sum_pow (fun m : {m // m∈H} => τ/(m.val:ℝ)) j]
      rw [Finset.sum_coe_sort H (fun m=>τ/(m:ℝ))]

#print axioms pratt_attach_huge_word_mass
end
end Pratt
