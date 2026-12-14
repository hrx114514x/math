import Suite.PrattResumeFKLSmallWeighted
import Suite.PrattResumeFKLLargeWeighted
import Suite.PrattResumeFKLActualEarly

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

private theorem pratt_fkl_word_product (s : ℝ) (w : List ℕ) :
    prattFKLChainWeight s w=((w.prod:ℕ):ℝ)^(-s) := by
  induction w with
  | nil => simp [prattFKLChainWeight]
  | cons m w ih =>
    simp only [prattFKLChainWeight,List.map_cons,List.prod_cons,Nat.cast_mul] at ih ⊢
    rw [Real.mul_rpow (by positivity) (by positivity),ih]

/-- Independent fixed-exponent proof of the exact FKL count interface
    used by the original tiny-run argument. No reference to PNT,
    Bombieri–Vinogradov, or an assumed external chain count. -/
theorem pratt_fkl_fixed_exponent_chain_count (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ,0<C ∧ PrattFKLCount η C := by
  let s := 1+η
  have hs : 1<s := by unfold s; linarith
  obtain ⟨y,hy,A,hA,HA⟩:=pratt_fkl_large_start_weight s hs
  obtain ⟨C,hC,HC⟩:=pratt_fkl_small_start_extension s A hs hA y HA
  refine ⟨C,hC,?_⟩
  intro q hq hq₂ R hR S hS
  have hRp : 0<R := by linarith
  have hW (w : List ℕ) (hw : w∈S) : R^(-s)≤prattFKLChainWeight s w := by
    have hW : 0<w.prod := by
      rw [←primePathForm_leading_product]
      exact primePathForm_positive w (fun m hm=>(by decide : 0<2).trans_le ((hS w hw).1 m hm))
    have H : (w.prod:ℝ)≤(readPrimePath q w:ℝ)/(q:ℝ) := by
      apply (le_div_iff₀ (by exact_mod_cast hq.pos)).mpr
      exact_mod_cast (show w.prod*q≤readPrimePath q w by
        rw [primePathForm_read,primePathForm_leading_product]
        exact Nat.le_add_right _ _)
    rw [pratt_fkl_word_product]
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hW) (H.trans (hS w hw).2.2)
      (by linarith)
  have HC' := HC q hq S (fun w hw=>⟨(hS w hw).1,(hS w hw).2.1⟩)
  have HA' : (S.card:ℝ)*R^(-s)≤C := by
    have H := (Finset.sum_le_sum hW).trans HC'
    simpa only [Finset.sum_const,nsmul_eq_mul] using H
  have HC'' := mul_le_mul_of_nonneg_right HA' (Real.rpow_nonneg hRp.le s)
  rw [mul_assoc,←Real.rpow_add hRp,neg_add_cancel,Real.rpow_zero,mul_one] at HC''
  exact HC''

#print axioms pratt_fkl_fixed_exponent_chain_count
end
end Pratt
