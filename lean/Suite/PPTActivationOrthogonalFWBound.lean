import Suite.PPTActivationOrthogonalPolynomial
import Mathlib.LinearAlgebra.StdBasis
namespace PPTActivationOrthogonal
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2900000
variable {D W : Type} [Fintype D] [Fintype W] [DecidableEq D]

theorem squarefree_indicator_sum (S T : Finset D) (F : Type) [Semiring F] :
    (∑ i∈S, (if i∈T then 1 else 0:F))=((S∩T).card:F) := by
  classical
  rw [Finset.sum_boole]
  congr 1

theorem squarefree_diagonal_bound (p : ℕ) [Fact p.Prime] (samples : W→Finset D)
    (on : ∀ w,(samples w).card=2*p)
    (off : ∀ w v,w≠v→
      1≤(samples w∩samples v).card ∧ (samples w∩samples v).card<2*p ∧ (samples w∩samples v).card≠p) :
    Fintype.card W≤Fintype.card {S : Finset D // S.card≤p-1} := by
  classical
  let J := Finset.Icc 1 (p-1)
  let G (w : W) : W→ZMod p := fun v=>∏ j∈J,
    ((∑ i∈samples w,(if i∈samples v then 1 else 0:ZMod p))-(j:ZMod p))
  let P := squarefreeEvaluationSpan (F:=ZMod p) samples (p-1)
  have hc : J.card=p-1 := by simp [J]
  have gP (w : W) : G w∈P := by
    have h := squarefreeEvaluation_product_affine_span samples (samples w) (fun j : ℕ=>(j:ZMod p)) J
    rwa [hc] at h
  have pp : 0<p := (Fact.out : p.Prime).pos
  have g0 (w : W) : G w w≠0 := by
    unfold G
    apply Finset.prod_ne_zero_iff.mpr
    intro j mem
    have hj := Finset.mem_Icc.mp mem
    rw [squarefree_indicator_sum,Finset.inter_self,on,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_sub,neg_ne_zero]
    intro z
    have dvd := (ZMod.natCast_zmod_eq_zero_iff_dvd j p).mp z
    have le := Nat.le_of_dvd (by omega : 0<j) dvd
    omega
  have gOff (w v : W) (d : w≠v) : G w v=0 := by
    let c := (samples w∩samples v).card
    obtain ⟨cp,cp',cne⟩ := off w v d
    change 1≤c at cp
    change c<2*p at cp'
    change c≠p at cne
    have modpos : 0<c%p := by
      by_cases hh : c<p
      · rwa [Nat.mod_eq_of_lt hh]
      · have hle : p≤c := by omega
        have es : (c-p)%p=c-p := Nat.mod_eq_of_lt (by omega)
        rw [Nat.mod_eq_sub_mod hle,es]
        omega
    have mem : c%p∈J := Finset.mem_Icc.mpr ⟨modpos,by have hh := Nat.mod_lt c pp; omega⟩
    unfold G
    apply Finset.prod_eq_zero mem
    rw [squarefree_indicator_sum]
    change (c:ZMod p)-(c%p:ℕ)=0
    simp only [sub_eq_zero]
    exact (ZMod.natCast_zmod_val (c:ZMod p)).symm.trans (by rw [ZMod.val_natCast])
  let δ (w : W) : W→ZMod p := fun v=>if v=w then 1 else 0
  have basis (w : W) : δ w∈P := by
    have eq : δ w= (G w w)⁻¹•G w := by
      funext v
      by_cases e : v=w
      · subst v
        simp [δ,Pi.smul_apply,inv_mul_cancel₀ (g0 w)]
      · simp [δ,e,Pi.smul_apply,gOff w v (Ne.symm e)]
    rw [eq]
    exact P.smul_mem _ (gP w)
  have top : P=⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro v
    have e : v=∑ w,v w•δ w := by
      funext j
      simp [Finset.sum_apply,Pi.smul_apply,δ,Finset.sum_ite_eq']
    rw [e]
    exact P.sum_mem (fun w _=>P.smul_mem _ (basis w))
  have bound := finrank_range_le_card (R:=ZMod p)
      (fun S : {S : Finset D // S.card≤p-1}=>squarefreeEvaluation (F:=ZMod p) samples S.val)
  change Module.finrank (ZMod p) P≤_ at bound
  rw [top,finrank_top,Module.finrank_fintype_fun_eq_card] at bound
  exact bound

#print axioms squarefree_diagonal_bound
end
end PPTActivationOrthogonal
