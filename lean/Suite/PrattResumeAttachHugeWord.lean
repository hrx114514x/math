import Suite.PrattResumeAttachFirstForms
import Suite.PrattResumeResidueCounting

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- Direct affine sieve in the first multiplier for one actual fixed
    continuation word, summed over all starting multiplier residues. -/
theorem pratt_attach_huge_word_count (M q : ℕ) (w : List ℕ)
    (hq : 0<q) (hw : ∀ m∈w,0<m)
    (hM : Real.exp (10000+Real.exp 2)≤(M:ℝ))
    (hK : 100000*((w.length+1:ℕ):ℝ)*Real.log (Real.log (M:ℝ))≤Real.log (M:ℝ))
    (hCoeff : ∀ i : Fin (w.length+1),
      ((prattAttachmentFirstForm q w i).1:ℝ)≤Real.exp ((Real.log (M:ℝ))^3) ∧
      ((prattAttachmentFirstForm q w i).2:ℝ)≤Real.exp ((Real.log (M:ℝ))^3)) :
    (((Finset.range M).filter fun x=>∀ i : Fin (w.length+1),
      (readPrimePath ((M+1+x)*q+1) (w.take i)).Prime).card:ℝ) ≤
        2*(M:ℝ)*(((10000*Real.exp 12)*((w.length+1:ℕ):ℝ)*Real.log (Real.log (M:ℝ)))/
           Real.log (M:ℝ))^(w.length+1) := by
  classical
  let K := w.length+1
  let R := pratt_base_modulus (Real.log (M:ℝ))
  let p (i : Fin K) := prattAttachmentFirstForm q w i
  let a (i : Fin K) := (p i).1
  let b (i : Fin K) := (p i).2
  let T := ((10000*Real.exp 12)*(K:ℝ)*Real.log (Real.log (M:ℝ)))/Real.log (M:ℝ)
  let E := (Finset.range M).filter (fun x=>∀ i : Fin K,
    (readPrimePath ((M+1+x)*q+1) (w.take i)).Prime)
  let f (x : ℕ) : ZMod R := ((M+1+x:ℕ):ZMod R)
  have hR := pratt_base_modulus_pos (Real.log (M:ℝ))
  change (E.card:ℝ)≤2*(M:ℝ)*T^K
  apply pratt_sum_starting_residues R hR E f
  intro r
  have ha (i : Fin K) : 0<a i := Nat.mul_pos hq (primePathForm_positive _ (fun m hm=>hw m (List.mem_of_mem_take hm)))
  have hd (i j : Fin K) (hij : i≠j) : a i*b j≠a j*b i := by
    have hi' : (i:ℕ)≤w.length := by have H:=i.isLt; unfold K at H; omega
    have hj' : (j:ℕ)≤w.length := by have H:=j.isLt; unfold K at H; omega
    have H : (i:ℕ)≠j := fun e=>hij (Fin.ext e)
    rcases lt_or_gt_of_ne H with hh|hh
    · exact (pratt_attachment_first_forms_det_positive q hq w hw i j hh hj').ne'
    · exact (pratt_attachment_first_forms_det_positive q hq w hw j i hh hi').ne
  let D : Finset Unit := {()}
  have HH := pratt_affine_weighted_incidence D M (fun _=>K) (fun _=>a) (fun _=>b)
    (fun _=>1) hM (fun _ _=>show 0<w.length+1 from Nat.succ_pos _) (fun _ _=>hK) (fun _ _=>by norm_num)
    (fun _ _=>ha) (fun _ _=>hd) (fun _ _=>hCoeff) r (E.filter (fun x=>f x=r))
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) 1 (by norm_num)
  have HLow : ∀ x∈E.filter (fun x=>f x=r), (1:ℝ) ≤ ∑ d∈D,
      if ((M+1+x:ℕ):ZMod R)=r ∧ ∀ i,(a i*(M+1+x)+b i).Prime then (1:ℝ) else 0 := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have HX := (Finset.mem_filter.mp hx'.1).2
    have HH' : ∀ i,(a i*(M+1+x)+b i).Prime := fun i=>by
      change ((prattAttachmentFirstForm q w i).1*(M+1+x)+(prattAttachmentFirstForm q w i).2).Prime
      rw [pratt_attachment_first_form_read]
      exact HX i
    have hr : ((M+1+x:ℕ):ZMod R)=r := hx'.2
    simp [D,hr,HH']
  have G := HH HLow
  simp only [D,Finset.sum_singleton,one_mul,mul_one] at G
  change ((E.filter fun x=>f x=r).card:ℝ)≤2*((M:ℝ)/(R:ℝ))*T^K at G
  exact G.trans_eq (by ring)

#print axioms pratt_attach_huge_word_count
end
end Pratt
