import Suite.FKSGroupGainRigidityMinimizer
import Suite.FKSGroupGainRigidityOutside

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem gain_discount_inverse_rank (k : ℕ) (hk : 1≤k) : 1/(k:ℝ)≤discount k := by
  have hK : (1:ℝ)≤k := by exact_mod_cast hk
  have hK0 : (0:ℝ)<k := by linarith only [hK]
  have HR : rankFactor k≤(k:ℝ) := by
    have H : (1:ℝ)/(k:ℝ)≤1 := (div_le_one hK0).mpr hK
    unfold rankFactor
    linarith only [H]
  exact div_le_div_of_nonneg_left one_pos.le (rankFactor_pos hk) HR

/-- The exact minimizer gives quantitatively tight point marginals
on the union of the short edges and charges every larger edge
entirely in that union through its strict first variation. -/
theorem gain_rigidity_inside_mass (ed : E→Finset V) (x : E→ℝ) (e₀ : E) (k : ℕ)
    (hx : Feasible ed x) (hne : ∀ e,(ed e).Nonempty)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty) (hk : 3≤k) (hk₀ : (ed e₀).card=k)
    (hmin : ∀ e,k≤(ed e).card) (hY : 1-gainRigidityTolerance k≤∑ e,edgeMass ed x e) :
    let L := minRankSet ed k
    let W := L.biUnion ed
    ∀ J : Finset E, (∀ f∈J,k<(ed f).card ∧ ed f⊆W) →
      (∑ e∈J,edgeMass ed x e)≤2*(k:ℝ)*gainRigidityTolerance k := by
  classical
  intro L W J hJ
  let t := gainRigidityTolerance k
  let y := edgeMass ed x
  let Y := ∑ e,y e
  let μ (e : E) := y e/Y
  let g := discount k
  let A := starSurcharge (k:ℝ)
  obtain ⟨ht,ht',_,ht3⟩ := gain_rigidity_small_tolerance k hk
  change 0≤t at ht
  change t≤1/1000000 at ht'
  change (k:ℝ)^3*t=1/1000000 at ht3
  obtain ⟨ν,hν,_,hvLo,hvHi,hVar,hMarg,hCost⟩ :=
    gain_rigidity_actual_minimizer ed x e₀ k t hx hne hcl hk hk₀ hmin ht ht' hY
  change 1+A≤Moments ed ν at hvLo
  change Moments ed ν≤1+A+2*t at hvHi
  change (∑ e,μ e*(EdgeDot ed ν e-Moments ed ν))≤t at hCost
  have hr (e : E) : 1≤(ed e).card := (hne e).card_pos
  have hy (e : E) : 0≤y e := mul_nonneg (sampling_discount_nonneg (hr e)) (hx.1 e)
  have hY0 : 0<Y := by change 1-t≤Y at hY; linarith only [hY,ht']
  have hY1 : Y≤1 := clique_mass_le_one ed x hne hx hcl
  have hμ0 (e : E) : 0≤μ e := div_nonneg (hy e) hY0.le
  have hk3 : (3:ℝ)≤k := by exact_mod_cast hk
  have hk0 : (0:ℝ)<k := by linarith only [hk3]
  have hA : 1+A=(k:ℝ)*g := by
    have H := star_card_surcharge (by omega : 1≤k)
    exact (by linarith only [show (k:ℝ)*g-1=A from H])
  have hLow (v : V) (hv : v∈W) : g-10*((k:ℝ)-1)*t≤pointMass ed ν v := by
    obtain ⟨e,he,hvE⟩ := Finset.mem_biUnion.mp hv
    have hke : (ed e).card=k := (Finset.mem_filter.mp he).2
    have HV := (hvLo.trans (hVar e))
    rw [edgeDot_sum_points,← Finset.sum_erase_add _ _ hvE,hA] at HV
    have HM : (∑ u∈(ed e).erase v,pointMass ed ν u)≤((k:ℝ)-1)*(g+10*t) := by
      calc
        _ ≤ ∑ _u∈(ed e).erase v,(g+10*t) := Finset.sum_le_sum (fun u _=>hMarg u)
        _ = _ := by
          simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hvE,hke,
            Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
    nlinarith only [HV,HM]
  have hSmall : 10*(k:ℝ)^2*t≤1/(2*(k:ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0<2*(k:ℝ))).mpr
    nlinarith only [ht3]
  have hg := gain_discount_inverse_rank k (by omega)
  let b := g-10*((k:ℝ)-1)*t
  have hb : 0≤b := by
    have H := mul_le_mul_of_nonneg_right
      (show 10*((k:ℝ)-1)≤10*(k:ℝ)^2 by nlinarith only [hk3,sq_nonneg ((k:ℝ)-2)]) ht
    have hi : 1/(2*(k:ℝ))≤1/(k:ℝ) :=
      div_le_div_of_nonneg_left one_pos.le hk0 (by linarith only [hk3])
    change 0≤g-10*((k:ℝ)-1)*t
    linarith only [H,hSmall,hi,hg]
  have hStrict (e : E) (he : e∈J) : 1/(2*(k:ℝ))≤EdgeDot ed ν e-Moments ed ν := by
    obtain ⟨hRank,hSub⟩ := hJ e he
    have HH : ((k:ℝ)+1)*b≤EdgeDot ed ν e := by
      rw [edgeDot_sum_points]
      calc
        _ ≤ ((ed e).card:ℝ)*b :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hRank)) hb
        _ = ∑ _v∈ed e,b := by simp
        _ ≤ _ := Finset.sum_le_sum (fun v hv=>hLow v (hSub hv))
    have Hdiff : ((k:ℝ)+1)*b - (1+A+2*t) ≥ 1/(2*(k:ℝ)) := by
      have Hinv : 1/(k:ℝ)=2*(1/(2*(k:ℝ))) := by ring
      unfold b
      rw [hA]
      nlinarith only [hg,hSmall,ht,Hinv]
    exact Hdiff.trans (sub_le_sub HH hvHi)
  have hNeg (e : E) : 0≤μ e*(EdgeDot ed ν e-Moments ed ν) :=
    mul_nonneg (hμ0 e) (sub_nonneg.mpr (hVar e))
  have hM (e : E) (he : e∈J) := mul_le_mul_of_nonneg_left (hStrict e he) (hμ0 e)
  have H : (∑ e∈J,μ e*(1/(2*(k:ℝ))))≤t := by
    exact (Finset.sum_le_sum hM).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun e _ _=>hNeg e)).trans hCost)
  rw [← Finset.sum_mul,← div_eq_mul_one_div] at H
  have HP := (div_le_iff₀ (by positivity : 0<2*(k:ℝ))).mp H
  change (∑ e∈J,y e)≤2*(k:ℝ)*t
  change (∑ e∈J,y e/Y)≤t*(2*(k:ℝ)) at HP
  rw [← Finset.sum_div] at HP
  have HM := (div_le_iff₀ hY0).mp HP
  exact HM.trans (by
    have HR := mul_le_mul_of_nonneg_left hY1 (show 0≤t*(2*(k:ℝ)) by positivity)
    nlinarith only [HR])

#print axioms gain_rigidity_inside_mass
end
end FKS
