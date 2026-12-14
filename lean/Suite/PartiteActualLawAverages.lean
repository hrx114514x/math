import Suite.PartiteActualDrawAccount
import Suite.FKSExpectation

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {edges : E→Finset V} {h : E→ℝ} {s : Finset E}

theorem partite_average_draw_clique_account
    (loc : PartiteFourLocal edges) (x : E→ℝ) (hx : Feasible edges x)
    {A : BlockerAssignment edges h s} (p : PartiteTiePalette A)
    (he : ∀ e,(edges e).Nonempty) (hh : ∀ e,0<h e) (hs : MaximalWeight edges h s) :
    closedSurplus edges (partiteTarget edges x)+partiteMatchedReserve edges x≤
      ((s.card:ℝ)-(∑ e,partiteTarget edges x e))/3+
        ∑ e,partiteExpectedClientCost p e*partiteTarget edges x e := by
  letI := partite_trial_nonempty A he
  let y := partiteTarget edges x
  let n : ℝ := Fintype.card (PartiteTrial A)
  have n0 : 0<n := by
    change (0:ℝ)<(Fintype.card (PartiteTrial A):ℝ)
    exact_mod_cast Fintype.card_pos (α:=PartiteTrial A)
  have z := Finset.sum_le_sum (fun q (_ : q∈(Finset.univ : Finset (PartiteTrial A)))=>
    partite_actual_draw_clique_account loc x hx p q he hh hs)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib] at z
  rw [Finset.sum_comm] at z
  simp only [←Finset.sum_mul] at z
  have ident : n*(∑ e,partiteExpectedClientCost p e*y e)=
      ∑ e,(∑ q : PartiteTrial A,partiteRawClientCost p q e)*y e := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    unfold partiteExpectedClientCost
    change n*((∑ q,partiteRawClientCost p q e)/n*y e)=_
    field_simp [n0.ne']
  change n*(closedSurplus edges y+partiteMatchedReserve edges x)≤
    n*((↑s.card-∑ e,y e)/3)+_ at z
  rw [←ident,←mul_add] at z
  exact le_of_mul_le_mul_left z n0

theorem partite_probability_row_mass (p : Finset E→ℝ) (c : Finset E→E→ℝ)
    (y : E→ℝ) (k : ℝ) (L : ∀ e,marginal p e=k*y e) :
    (∑ s : Finset E,∑ t : Finset E,p s*p t*
      ((∑ e∈s,c t e)+(∑ e∈t,c s e)))=
       2*k*(∑ s : Finset E,p s*(∑ e,c s e*y e)) := by
  let R (s t : Finset E) := p s*p t*(∑ e∈t,c s e)
  have W : (∑ s : Finset E,∑ t : Finset E,p s*p t*(∑ e∈s,c t e))=
      ∑ s : Finset E,∑ t : Finset E,R s t := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    dsimp [R]
    ring
  have T (s : Finset E) : (∑ t : Finset E,R s t)=p s*k*(∑ e,c s e*y e) := by
    unfold R
    simp only [mul_assoc]
    rw [←Finset.mul_sum,expected_additive_statistic]
    simp only [L]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  simp only [mul_add,Finset.sum_add_distrib]
  rw [W]
  change (∑ s : Finset E,∑ t : Finset E,R s t)+(∑ s : Finset E,∑ t : Finset E,R s t)=_
  simp_rw [T]
  have A : (∑ s : Finset E,p s*k*(∑ e,c s e*y e))=
      k*(∑ s : Finset E,p s*(∑ e,c s e*y e)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [A]
  ring

theorem partite_probability_draw_lower (p : Finset E→ℝ) (c : Finset E→E→ℝ)
    (y : E→ℝ) (k a : ℝ) (pk : ∀ m,0≤p m) (pt : ∑ m,p m=1)
    (hk : k≤1) (y0 : ∀ e,0≤y e) (L : ∀ e,marginal p e=k*y e)
    (B : ∀ s,0<p s→a≤((s.card:ℝ)-(∑ e,y e))/3+(∑ e,c s e*y e)) :
    a≤∑ s : Finset E,p s*(∑ e,c s e*y e) := by
  let S := ∑ e,y e
  have z (s : Finset E) : p s*a≤p s*(((s.card:ℝ)-S)/3+(∑ e,c s e*y e)) := by
    rcases (pk s).lt_or_eq with pos|zero
    · exact mul_le_mul_of_nonneg_left (B s pos) pos.le
    · simp [←zero]
  have K := Finset.sum_le_sum (fun s (_ : s∈Finset.univ)=>z s)
  have H : (∑ s : Finset E,p s*(((s.card:ℝ)-S)/3))=(k*S-S)/3 := by
    simp only [←mul_div_assoc,mul_sub,←Finset.sum_div,Finset.sum_sub_distrib,
      ←Finset.sum_mul,pt,one_mul,expected_card,L]
    rw [←Finset.mul_sum]
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,pt,one_mul,H] at K
  have G := mul_le_mul_of_nonneg_right hk (Finset.sum_nonneg (fun e _=>y0 e) : 0≤S)
  linarith only [K,G]

#print axioms partite_average_draw_clique_account
#print axioms partite_probability_row_mass
#print axioms partite_probability_draw_lower
end
end FKS
