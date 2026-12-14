import Suite.PrattResumeFKLRoughPart
import Suite.PrattResumeFKLResidueRow

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000

private theorem fkl_geometric_positive_exponents (p K : ℕ) (s : ℝ)
    (hp : 2≤p) (hs : 1<s) :
    ∑ e : Fin K,((p:ℝ)^(-s))^(e.val+1)≤1/((p:ℝ)^s-1) := by
  let b := (p:ℝ)^(-s)
  have hpp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have hp1 : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have hpow : 1<(p:ℝ)^s := Real.one_lt_rpow hp1 (by linarith)
  have hb : 0<b := Real.rpow_pos_of_pos hpp _
  have hb₁ : b<1 := by
    unfold b
    rw [Real.rpow_neg hpp.le]
    exact inv_lt_one_of_one_lt₀ hpow
  change (∑ e : Fin K,b^(e.val+1))≤_
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>b^(j+1))]
  simp only [pow_succ]
  rw [←Finset.sum_mul]
  have HG : (∑ j∈Finset.range K,b^j)≤1/(1-b) := by
    apply (le_div_iff₀ (sub_pos.mpr hb₁)).mpr
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hb.le _)
  refine (mul_le_mul_of_nonneg_right HG hb.le).trans_eq ?_
  unfold b
  rw [Real.rpow_neg hpp.le]
  have hp' : (p:ℝ)^s≠0 := (Real.rpow_pos_of_pos hpp _).ne'
  field_simp [hp',(sub_pos.mpr hpow).ne'] <;> ring

/-- Finite exact integer factorization bounds the harmonic mass of a
    prescribed mandatory-prime support. The rough contribution is
    separated explicitly and the exponent box is finite. -/
theorem pratt_fkl_mandatory_support_mass (P D S : Finset ℕ) (s U : ℝ)
    (hs : 1<s) (hU : 0≤U) (hP : ∀ p∈P,p.Prime) (hDP : D⊆P)
    (hM : ∀ m∈S,0<m)
    (hSupp : ∀ m∈S,∀ p∈P,p∈D ↔ p∣m)
    (hRough : ∑ r∈S.image (prattFKLRoughPart P),(r:ℝ)^(-s)≤U) :
    ∑ m∈S,(m:ℝ)^(-s)≤U*∏ p∈D,1/((p:ℝ)^s-1) := by
  classical
  let K := (S.sup (fun m=>D.sup (fun p=>m.factorization p)))+1
  let R := S.image (prattFKLRoughPart P)
  let B := R ×ˢ (Finset.univ : Finset (↥D→Fin K))
  let a (m : ↥S) (p : ↥D) : Fin K :=
    ⟨m.val.factorization p.val-1,by
      have H : m.val.factorization p.val≤D.sup (fun p=>m.val.factorization p) :=
        Finset.le_sup (f:=fun p=>m.val.factorization p) p.prop
      have H' : D.sup (fun p=>m.val.factorization p)≤S.sup (fun m=>D.sup (fun p=>m.factorization p)) :=
        Finset.le_sup (f:=fun m=>D.sup (fun p=>m.factorization p)) m.prop
      exact Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (H.trans H'))⟩
  let f (m : ↥S) : ℕ×(↥D→Fin K) := (prattFKLRoughPart P m.val,a m)
  have hE (m : ↥S) (p : ↥D) : (a m p).val+1=m.val.factorization p.val := by
    have hpP := hDP p.prop
    have H := (hP p.val hpP).factorization_pos_of_dvd (hM _ m.prop).ne'
      ((hSupp m.val m.prop p.val hpP).mp p.prop)
    exact Nat.sub_add_cancel H
  have hRec (m : ↥S) : m.val=(f m).1*pratt_euler_number D (fun p=>((f m).2 p).val+1) := by
    have H := pratt_fkl_rough_factorization P D m.val hP hDP (hM _ m.prop).ne' (hSupp _ m.prop)
    change m.val=(f m).1*pratt_euler_number D (fun p=>(a m p).val+1)
    rw [show (fun p=>(a m p).val+1)=(fun p : ↥D=>m.val.factorization p.val) from funext (hE m)]
    exact H
  have hf : Function.Injective f := by
    intro m n H
    apply Subtype.ext
    rw [hRec m,hRec n,H]
  let g (x : ℕ×(↥D→Fin K)) : ℝ :=
    (x.1:ℝ)^(-s)*∏ p : ↥D, ((p.val:ℝ)^(-s))^((x.2 p).val+1)
  have hEq (m : ↥S) : (m.val:ℝ)^(-s)=g (f m) := by
    unfold g
    conv_lhs => rw [hRec m]
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),pratt_euler_number,Nat.cast_prod,
      ←Real.finset_prod_rpow]
    swap
    · intro p _
      positivity
    congr 1
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.cast_pow,←Real.rpow_mul_natCast (by positivity),
      ←Real.rpow_natCast_mul (by positivity),mul_comm]
  have hSub : (Finset.univ : Finset ↥S).image f⊆B := by
    intro x hx
    obtain ⟨m,_,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ m.prop,Finset.mem_univ _⟩
  have hNon (x : ℕ×(↥D→Fin K)) : 0≤g x := by unfold g; positivity
  have hBox :
      ∑ f : (↥D→Fin K),∏ p : ↥D,((p.val:ℝ)^(-s))^((f p).val+1)≤
        ∏ p∈D,1/((p:ℝ)^s-1) := by
    rw [← Fintype.prod_sum (fun (p : ↥D) (e : Fin K)=>((p.val:ℝ)^(-s))^(e.val+1))]
    have H := Finset.prod_le_prod (fun p (_ : p∈Finset.univ)=>by positivity)
      (fun (p : ↥D) _=>fkl_geometric_positive_exponents p.val K s (hP _ (hDP p.prop)).two_le hs)
    exact H.trans_eq (Finset.prod_coe_sort D (fun p : ℕ=>1/((p:ℝ)^s-1)))
  calc
    _ = ∑ m : ↥S,(m.val:ℝ)^(-s) := (Finset.sum_coe_sort S (fun m : ℕ=>(m:ℝ)^(-s))).symm
    _ = ∑ m : ↥S,g (f m) := Finset.sum_congr rfl (fun m _=>hEq m)
    _ = ∑ x∈(Finset.univ : Finset ↥S).image f,g x :=
      (Finset.sum_image hf.injOn).symm
    _ ≤ ∑ x∈B,g x := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun x _ _=>hNon x)
    _ = (∑ r∈R,(r:ℝ)^(-s))*
      (∑ f : (↥D→Fin K),∏ p : ↥D,((p.val:ℝ)^(-s))^((f p).val+1)) := by
      unfold B
      rw [Finset.sum_product]
      simp only [g,←Finset.mul_sum]
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul hRough hBox (by positivity) hU

#print axioms pratt_fkl_mandatory_support_mass
end
end Pratt
