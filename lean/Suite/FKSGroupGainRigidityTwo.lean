import Suite.FKSSamplingNearCliqueGeometry
import Suite.FKSGroupGainActualDeficit

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Statement (A) at minimum rank two, with the gain manuscript's
universal constants, not the n-dependent preliminary tolerance. -/
theorem gain_local_rigidity_min_rank_two (ed : E→Finset V) (x : E→ℝ) (e₀ : E)
    (he : ∀ e,(ed e).Nonempty) (hx : Feasible ed x) (hInj : Function.Injective ed)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty)
    (hRank : (ed e₀).card=2) (hmin : ∀ e,2 ≤ (ed e).card)
    (hY : 1-(1/10^6)/(2:ℝ)^3 ≤ ∑ e,edgeMass ed x e) :
    let S := minRankSet ed 2
    (∃ P : SupportedPlane (fun e : ↥S => ed e.val) (fun _ => 1/(2:ℝ)), P.k=2) ∧
    0 ≤ rankFactor 2-∑ e∈S,x e ∧ rankFactor 2-∑ e∈S,x e ≤ 64*(1/10^6)/2 := by
  obtain ⟨H,HP,HB⟩ := near_clique_rigidity ed x e₀ he hx hInj hcl 2 (by decide) hRank hmin
    ((1/10^6)/(2:ℝ)^3) (by norm_num) (by norm_num) (by norm_num) hY
  exact ⟨H,HP,HB.trans (by norm_num)⟩

/-- The literal increased envelope on a reduced positive basic clique
inherits the rank-independent normalized gap c₀/(2n³). -/
theorem gain_increased_uniform_clique_gap
    (ed : E→Finset V) (H Q : Finset E) (y z : E→ℝ) (n : ℕ)
    (hn : 1 ≤ n) (hQ : Q⊆H) (hmin : ∀ e∈Q,1 ≤ (ed e).card)
    (hmax : ∀ e∈Q,(ed e).card ≤ n)
    (hcl : ∀ e∈Q,∀ f∈Q,e≠f→¬Disjoint (ed e) (ed f))
    (hy : ∀ e∈Q,0 ≤ y e) (hz : ∀ e∈Q,0 ≤ z e)
    (hTar : ∀ e∈Q,z e ≤ (1+(1/10^28)/((ed e).card:ℝ)^3)*y e)
    (hGap : gainResidualCliqueGap ed H y (1/10^6)) :
    (∑ e∈Q,z e) ≤ 1-(1/10^6)/(2*(n:ℝ)^3) := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnD : (1:ℝ) ≤ 2*(n:ℝ)^3 := by
    have H := one_le_pow₀ hnR (n:=3)
    linarith only [H]
  by_cases hne : Q.Nonempty
  · obtain ⟨e,he,hk⟩ := Finset.exists_min_image Q (fun e=>(ed e).card) hne
    have HF := (gain_gap_piece_mass ed Q y z (1/10^6) (1/10^28)
      (by norm_num) (by norm_num) (by norm_num) hz hy hTar (ed e).card (hmin e he) hk
      (hGap Q hQ hcl e he hk)).1
    apply HF.trans (sub_le_sub_left _ _)
    have HK : (0:ℝ)<(ed e).card := by exact_mod_cast (show 0<(ed e).card by have H:=hmin e he; omega)
    have Hden : (2:ℝ)*((ed e).card:ℝ)^3≤2*(n:ℝ)^3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact_mod_cast Nat.pow_le_pow_left (hmax e he) 3
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) Hden
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
    have H : (1/10^6:ℝ)/(2*(n:ℝ)^3)≤1 :=
      (div_le_iff₀ (zero_lt_one.trans_le hnD)).mpr ((by norm_num : (1/10^6:ℝ) ≤ 1).trans (by simpa using hnD))
    linarith only [H]

#print axioms gain_local_rigidity_min_rank_two
#print axioms gain_increased_uniform_clique_gap
end
end FKS
