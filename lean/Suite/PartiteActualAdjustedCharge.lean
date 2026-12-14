import Suite.PartiteActualTieExpectedCost
import Suite.PartiteArithmetic

namespace FKS
open LeanSuite.PartiteArithmetic (tied_rank_at_least_five)
open LeanSuite.PartiteVectorMoment (rank_four_reserve rank_four_tied_after_debit)
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {edges : E→Finset V} {h : E→ℝ} {s : Finset E}

theorem partite_trial_fraction_monotone {n m : ℕ} (n0 : 0<n) (nm : n≤m) :
    ((n-1:ℕ):ℝ)/(n:ℝ)≤((m-1:ℕ):ℝ)/(m:ℝ) := by
  have nR : (0:ℝ)<n := by exact_mod_cast n0
  have nmR : (n:ℝ)≤m := by exact_mod_cast nm
  have mR := nR.trans_le nmR
  have H := one_div_le_one_div_of_le nR nmR
  rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_sub (by omega : 1≤m),
    sub_div,sub_div,div_self nR.ne',div_self mR.ne']
  linarith only [H]

def partiteDebit (a : BlockerAssignment edges h s) (e : E) : ℝ :=
  open Classical in if (edges e).card=4 ∧ 5≤(edges (a.pivot e)).card ∧
    2*loss edges s h e=h (a.pivot e) then 1/30 else 0

def partiteAdjustedCost {a : BlockerAssignment edges h s} (pal : PartiteTiePalette a)
    (e : E) : ℝ := partiteExpectedClientCost pal e-partiteDebit a e

theorem partite_adjusted_cost_general {a : BlockerAssignment edges h s}
    (pal : PartiteTiePalette a) (rank : ∀ e,4≤(edges e).card) (e : E) :
    partiteAdjustedCost pal e≤2/3 := by
  have C := partite_actual_all_costs_le_two_thirds pal rank e
  have B : 0≤partiteDebit a e := by unfold partiteDebit; split <;> norm_num
  exact (sub_le_self _ B).trans C

theorem partite_adjusted_cost_strict {a : BlockerAssignment edges h s}
    (pal : PartiteTiePalette a) (e : E) (H : 2*loss edges s h e<h (a.pivot e)) :
    partiteAdjustedCost pal e=0 := by
  unfold partiteAdjustedCost partiteDebit
  rw [partite_actual_strict_cost_zero pal e H]
  simp [H.ne]

theorem partite_adjusted_cost_tie {a : BlockerAssignment edges h s}
    (pal : PartiteTiePalette a) (rank : ∀ e,4≤(edges e).card) (e : E)
    (ht : 2*loss edges s h e=h (a.pivot e)) : partiteAdjustedCost pal e≤1/2 := by
  classical
  let f := a.pivot e
  let n := partitePaletteSize a f
  let i := (edges e).card
  let j := (edges f).card
  let G := (1/3+partiteDiscount i:ℝ)
  have he (e' : E) : (edges e').Nonempty := Finset.card_pos.mp (by have H:=rank e'; omega)
  have n0 : 0<n := partite_palette_size_pos a he f
  have N : n ≤ i+1 := (min_le_right _ _).trans
    (Nat.succ_le_succ (a.shortestTie_spec e f ((a.mem_tieClients e f).2 ⟨rfl,ht⟩)).2)
  have F : n≤j := min_le_left _ _
  have G0 : 0≤G := add_nonneg (by norm_num) (partite_discount_positive _ (rank e)).le
  have T := partite_actual_expected_tie_exact pal he e ht
  unfold partiteAdjustedCost partiteDebit
  change partiteExpectedClientCost pal e-(if i=4 ∧ 5≤j ∧ 2*loss edges s h e=h f then 1/30 else 0)≤1/2
  rw [T]
  change G*((n-1:ℕ):ℝ)/(n:ℝ)-(if i=4 ∧ 5≤j ∧ 2*loss edges s h e=h f then 1/30 else 0)≤1/2
  rw [mul_div_assoc]
  by_cases H : i=4
  · by_cases J : j=4
    · have n4 : n≤4 := J ▸ F
      have z := mul_le_mul_of_nonneg_left (partite_trial_fraction_monotone n0 n4) G0
      rw [show G=(2/3:ℝ) by dsimp [G]; rw [H]; norm_num [partiteDiscount]] at z ⊢
      simp only [H,J,show ¬(5:ℕ)≤4 by decide,false_and,and_false,if_false,sub_zero]
      norm_num at z
      linarith only [z]
    · have jr : 5≤j := by have h4 : 4≤j := rank f; omega
      have n5 : n≤5 := by simpa only [H] using N
      have z := mul_le_mul_of_nonneg_left (partite_trial_fraction_monotone n0 n5) G0
      rw [show G=(2/3:ℝ) by dsimp [G]; rw [H]; norm_num [partiteDiscount]] at z ⊢
      have ht' : 2*loss edges s h e=h f := ht
      rw [if_pos ⟨H,jr,ht'⟩]
      norm_num at z
      linarith only [z]
  · have i5 : 5 ≤ i := by have hi := rank e; omega
    have z := mul_le_mul_of_nonneg_left (partite_trial_fraction_monotone n0 N) G0
    have nEq : (((i+1)-1:ℕ):ℝ)/((i+1:ℕ):ℝ)=(i:ℝ)/((i:ℝ)+1) := by simp
    rw [nEq] at z
    simp only [H,false_and,if_false,sub_zero]
    exact z.trans (by simpa only [G,partiteDiscount,mul_div_assoc] using
      tied_rank_at_least_five (i:ℝ) (by exact_mod_cast i5))

def partiteLinkReserve (edges : E→Finset V) (e f : E) : ℝ :=
  (partiteDiscount (edges e).card)/(partiteDiscount (edges f).card)+
  (partiteDiscount (edges f).card)/(partiteDiscount (edges e).card)-2

theorem partite_rank_four_link_reserve (edges : E→Finset V) (e f : E)
    (er : (edges e).card=4) (fr : 5≤(edges f).card) :
    (1/12:ℝ)≤partiteLinkReserve edges e f := by
  unfold partiteLinkReserve partiteDiscount
  rw [er]
  exact rank_four_reserve _ (by exact_mod_cast fr)

#print axioms partite_adjusted_cost_tie
#print axioms partite_rank_four_link_reserve
end
end FKS
