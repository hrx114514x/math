import Suite.RankV10AffineOriginJet
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Isomorphisms

namespace PPTRank
open scoped BigOperators
open MvPolynomial
set_option maxHeartbeats 2400000

abbrev JetMonomial (σ : Type*) (k : ℕ) := {e : σ →₀ ℕ // e.degree < k}

private theorem sym_heq_of_val_eq {σ : Type*} {d e : ℕ}
    (a : Sym σ d) (b : Sym σ e) (h : a.1 = b.1) : HEq a b := by
  have hd : d = e := a.2.symm.trans (h ▸ b.2)
  subst e
  exact heq_of_eq (Subtype.ext h)

noncomputable def jetMonomialIndex {σ : Type*} [DecidableEq σ] (k : ℕ) :
    JetMonomial σ k ≃ Σ d : Fin k, Sym σ d where
  toFun e := ⟨⟨e.1.degree,e.2⟩,Sym.mk e.1.toMultiset (Finsupp.card_toMultiset _)⟩
  invFun s := ⟨s.2.1.toFinsupp,by
    change Finsupp.sum _ (fun _ => id) < k
    rw [← Finsupp.card_toMultiset,Multiset.toFinsupp_toMultiset,s.2.2]
    exact s.1.2⟩
  left_inv e := by
    apply Subtype.ext
    change e.1.toMultiset.toFinsupp = e.1
    exact Finsupp.toMultiset_toFinsupp e.1
  right_inv := by
    rintro ⟨d,s⟩
    apply Sigma.ext
    · apply Fin.ext
      change Finsupp.sum _ (fun _ => id) = d.val
      rw [← Finsupp.card_toMultiset,Multiset.toFinsupp_toMultiset]
      exact s.2
    · exact sym_heq_of_val_eq _ _ (Multiset.toFinsupp_toMultiset s.1)

private theorem origin_power_is_truncation_kernel {σ : Type*} [Fintype σ] (k : ℕ) :
    ∃ L : MvPolynomial σ ℂ →ₗ[ℂ] (JetMonomial σ k → ℂ),
      Function.Surjective L ∧
      LinearMap.ker L = ((affineJetPointIdeal (0:σ → ℂ))^k).restrictScalars ℂ := by
  classical
  letI : Fintype (JetMonomial σ k) := Fintype.ofEquiv _ (jetMonomialIndex k).symm
  let L : MvPolynomial σ ℂ →ₗ[ℂ] (JetMonomial σ k → ℂ) :=
    { toFun := fun p e => coeff e.1 p
      map_add' := by intro p q; ext e; simp
      map_smul' := by intro c p; ext e; simp [coeff_smul] }
  refine ⟨L,?_,?_⟩
  · intro y
    refine ⟨∑ e : JetMonomial σ k, monomial e.1 (y e),?_⟩
    ext e
    change coeff e.1 _ = _
    rw [coeff_sum]
    rw [Finset.sum_eq_single e]
    · simp
    · intro v _ hv
      rw [coeff_monomial,if_neg (fun he => hv (Subtype.ext he))]
    · simp
  · have heq := affine_order_ideal_eq_origin_point_power (σ:=σ) k
    ext p
    change (L p = 0) ↔ p ∈ _
    rw [← heq]
    exact ⟨fun h e he => congrFun h ⟨e,he⟩,fun h => funext fun e => h _ e.2⟩

/-- The literal k-th affine origin jet in two variables has the
triangular dimension corresponding to all monomials of degree < k. -/
theorem affine_origin_jet_finrank (k : ℕ) :
    Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ (affineJetPointIdeal 0)^k) = (k+1).choose 2 := by
  classical
  let E := jetMonomialIndex (σ:=Fin 2) k
  letI : Fintype (JetMonomial (Fin 2) k) := Fintype.ofEquiv _ E.symm
  let I := (affineJetPointIdeal (0:Fin 2 → ℂ))^k
  obtain ⟨L,hL,hK⟩ := origin_power_is_truncation_kernel (σ:=Fin 2) k
  let D := L.quotKerEquivOfSurjective hL
  have he := D.finrank_eq
  rw [hK] at he
  change Module.finrank ℂ (_ ⧸ I) = _ at he
  rw [he,Module.finrank_fintype_fun_eq_card,Fintype.card_congr E,Fintype.card_sigma]
  simp only [Sym.card_sym_eq_choose,Fintype.card_fin,
    show ∀ d : Fin k, 2+d.val-1=d.val+1 by intro d; omega,Nat.choose_succ_self_right]

  clear he D hK hL L I this E
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,zero_add]
    have hs : (∑ i : Fin k, ((i.succ : Fin (k+1)).val+1)) =
        (∑ i : Fin k, (i.val+1)) + k := by
      calc
        _ = ∑ i : Fin k, ((i.val+1)+1) := by rfl
        _ = (∑ i : Fin k, (i.val+1)) + k := by
          rw [Finset.sum_add_distrib]
          simp
    rw [hs,ih]
    have hpascal : (k+1+1).choose 2 = (k+1).choose 1 + (k+1).choose 2 :=
      Nat.choose_succ_succ (k+1) 1
    rw [hpascal, Nat.choose_one_right]
    omega

#print axioms affine_origin_jet_finrank
end PPTRank
