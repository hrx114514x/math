import Suite.FKSSamplingNearCliqueMass
import Suite.FKSSamplingUniformPlane
import Suite.FKSEqualityRestriction

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def minRankSet (ed : E→Finset V) (k : ℕ) : Finset E :=
  Finset.univ.filter (fun e => (ed e).card=k)

theorem near_clique_min_rank_bounds (ed : E → Finset V) (x : E → ℝ) (e₀ : E)
    (he : ∀ e,(ed e).Nonempty) (hx : Feasible ed x)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty) (k : ℕ)
    (hk : 2≤k) (hk' : (ed e₀).card=k) (hmin : ∀ e,k≤(ed e).card)
    (ε : ℝ) (hε : 0≤ε) (hε' : ε≤1/12)
    (hY : 1-ε≤∑ e,edgeMass ed x e) :
    0 ≤ rankFactor k-∑ e∈minRankSet ed k,x e ∧
    rankFactor k-∑ e∈minRankSet ed k,x e ≤ 31*(k:ℝ)^3*ε := by
  classical
  let y := edgeMass ed x
  let Y := ∑ e,y e
  let S := minRankSet ed k
  let T := Finset.univ.filter (fun e => k<(ed e).card)
  have hYp : 0<Y := by change 1-ε≤Y at hY; linarith only [hY,hε']
  have hY1 : Y≤1 := clique_mass_le_one ed x he hx hcl
  have hYl : 1-ε≤Y := hY
  have hYsplit : (∑ e∈S,y e)+(∑ e∈T,y e)=Y := by
    simp only [Y,S,T,minRankSet,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : (ed e).card=k
    · simp [H]
    · have H' : k<(ed e).card := lt_of_le_of_ne (hmin e) (Ne.symm H)
      simp [H,H']
  have hTail := near_clique_larger_rank_mass ed x e₀ he hx hcl k hk hk' hmin ε hε hε' hY
  change (∑ e∈T,y e/Y)≤_ at hTail
  rw [← Finset.sum_div] at hTail
  have hTail' : (∑ e∈T,y e)≤30*(k:ℝ)^2*ε :=
    ((div_le_iff₀ hYp).mp hTail).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hY1
        (show 0≤30*(k:ℝ)^2*ε by positivity))
  have hsY : 1-ε-30*(k:ℝ)^2*ε≤∑ e∈S,y e := by linarith only [hYl,hYsplit,hTail']
  have hy0 (e : E) : 0≤y e := mul_nonneg
    (sampling_discount_nonneg (Finset.card_pos.mpr (he e))) (hx.1 e)
  have hsY1 : (∑ e∈S,y e)≤1 := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hy0 e)).trans
    exact hY1
  have hsX : (∑ e∈S,y e)=(∑ e∈S,x e)/rankFactor k := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e heS
    have hE : (ed e).card=k := (Finset.mem_filter.mp heS).2
    simp only [y,edgeMass,hE,discount,one_div,div_eq_mul_inv,mul_comm,mul_one]
  rw [hsX] at hsY hsY1
  have hkR : 0<rankFactor k := rankFactor_pos (by omega)
  have hk2 : (2:ℝ)≤k := by exact_mod_cast hk
  have hk'0 : (0:ℝ)<k := by linarith only [hk2]
  have hkFac : rankFactor k≤k := by
    have H : (1:ℝ)/(k:ℝ)≤1 := (div_le_iff₀ hk'0).mpr (by linarith only [hk2])
    unfold rankFactor
    linarith only [H]
  have hslack : rankFactor k-(∑ e∈S,x e)≤(ε+30*(k:ℝ)^2*ε)*rankFactor k := by
    have H := (le_div_iff₀ hkR).mp hsY
    nlinarith only [H]
  have hSq : 1≤(k:ℝ)^2 := by nlinarith only [hk2,sq_nonneg ((k:ℝ)-2)]
  have hKeps : ε+30*(k:ℝ)^2*ε≤31*(k:ℝ)^2*ε := by
    have HH := mul_le_mul_of_nonneg_right hSq hε
    linarith only [HH]
  have Hmul : (ε+30*(k:ℝ)^2*ε)*rankFactor k≤31*(k:ℝ)^3*ε := by
    calc
      _ ≤ (31*(k:ℝ)^2*ε)*(k:ℝ) :=
        mul_le_mul hKeps hkFac hkR.le (by positivity)
      _ = _ := by ring
  have hUpper := (div_le_iff₀ hkR).mp hsY1
  exact ⟨by linarith only [hUpper],hslack.trans Hmul⟩

/-- Quantitative near-saturation yields the actual minimum-rank
    incidence plane with exactly the manuscript's 31 k³ ε deficit. -/
theorem near_clique_rigidity (ed : E → Finset V) (x : E → ℝ) (e₀ : E)
    (he : ∀ e,(ed e).Nonempty) (hx : Feasible ed x) (hInj : Function.Injective ed)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty) (k : ℕ)
    (hk : 2≤k) (hk' : (ed e₀).card=k) (hmin : ∀ e,k≤(ed e).card)
    (ε : ℝ) (hε : 0≤ε) (hε' : ε≤1/12) (hsmall : 31*(k:ℝ)^3*ε<1/(k:ℝ))
    (hY : 1-ε≤∑ e,edgeMass ed x e) :
    let S := minRankSet ed k
    (∃ P : SupportedPlane (fun e : ↥S => ed e.val) (fun _ => 1/(k:ℝ)), P.k=k) ∧
    0≤rankFactor k-∑ e∈S,x e ∧ rankFactor k-∑ e∈S,x e≤31*(k:ℝ)^3*ε := by
  classical
  let S := minRankSet ed k
  have H := near_clique_min_rank_bounds ed x e₀ he hx hcl k hk hk' hmin ε hε hε' hY
  have hX : (k:ℝ)-1<∑ e∈S,x e := by
    have HH := H.2.trans_lt hsmall
    unfold rankFactor at HH
    linarith only [HH]
  let ed' (e : ↥S) := ed e.val
  let x' (e : ↥S) := x e.val
  have hS : Feasible ed' x' := by
    refine ⟨fun e => hx.1 e.val,fun v => ?_⟩
    have H : (∑ e∈S,if v∈ed e then x e else 0) =
        (∑ e : ↥S,if v∈ed e.val then x e.val else 0) :=
      Finset.sum_subtype S (fun _ => Iff.rfl) _
    change (∑ e∈vertexRow ed' v,x' e)≤1
    simp only [vertexRow,Finset.sum_filter,ed',x']
    rw [← H,← Finset.sum_filter]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.subset_univ S))
      (fun e _ _ => hx.1 e)).trans (hx.2 v)
  have hx' : (k:ℝ)-1<∑ e : ↥S,x' e := by
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl) x]
    exact hX
  refine ⟨uniform_large_clique_is_plane ed' x' k hk
    (fun e => (Finset.mem_filter.mp e.property).2) (fun e f => hcl e.val f.val)
    (fun e f h => Subtype.ext (hInj h)) hS hx',H⟩

#print axioms near_clique_rigidity
end
end FKS
