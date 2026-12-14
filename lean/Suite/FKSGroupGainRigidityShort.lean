import Suite.FKSGroupGainRigidityOutside

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The original unused-capacity charge controls every short larger
edge with an actual point outside the minimum-rank union. -/
theorem gain_rigidity_outside_short_mass (ed : E→Finset V) (x : E→ℝ) (e₀ : E) (k : ℕ)
    (hx : Feasible ed x) (hne : ∀ e,(ed e).Nonempty)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty) (hk : 3≤k) (hk₀ : (ed e₀).card=k)
    (hmin : ∀ e,k≤(ed e).card) (hY : 1-gainRigidityTolerance k≤∑ e,edgeMass ed x e) :
    let W := (minRankSet ed k).biUnion ed
    ∀ J : Finset E, (∀ e∈J,(ed e).card≤2*k ∧ ¬ed e⊆W) →
      (∑ e∈J,edgeMass ed x e)≤8*(k:ℝ)*gainRigidityTolerance k := by
  classical
  intro W J hJ
  let t := gainRigidityTolerance k
  let y := edgeMass ed x
  let q (v : V) := 1-∑ f∈vertexRow ed v,x f
  let f (e : E) := (discount (ed e).card*y e)*∑ v∈ed e,q v
  have hq (v : V) : 0≤q v := sub_nonneg.mpr (hx.2 v)
  have hr (e : E) : 1≤(ed e).card := (hne e).card_pos
  have hy (e : E) : 0≤y e := mul_nonneg (sampling_discount_nonneg (hr e)) (hx.1 e)
  have hf (e : E) : 0≤f e :=
    mul_nonneg (mul_nonneg (sampling_discount_nonneg (hr e)) (hy e))
      (Finset.sum_nonneg (fun v _=>hq v))
  have hOutside := (gain_rigidity_outside_load ed x e₀ k hx hne hcl hk hk₀ hmin hY).2.2.1
  obtain ⟨ht,ht',_,_⟩ := gain_rigidity_small_tolerance k hk
  have ht₁ : t≤1/12 := ht'.trans (by norm_num)
  have Hmain := (gain_local_initial_normalized_budget ed x e₀ k t hx hne hcl hk hk₀ hmin ht ht₁ hY).2.2.2
  have HPos := (gain_rigidity_terms_nonneg ed x hx hne).1
  have HCap : gainRigidityUnused ed x≤2*t := by linarith only [Hmain,HPos]
  have hk3 : (3:ℝ)≤k := by exact_mod_cast hk
  have hK0 : (0:ℝ)<k := by linarith only [hk3]
  have hR : (0:ℝ)<(2*(k:ℝ)) := by positivity
  have hD : 1/(2*(k:ℝ))≤discount (2*k) := by
    have hd : rankFactor (2*k)≤2*(k:ℝ) := by
      unfold rankFactor
      push_cast
      have H : (1:ℝ)/(2*(k:ℝ))≤1 := (div_le_one hR).mpr (by linarith only [hk3])
      linarith only [H]
    exact div_le_div_of_nonneg_left one_pos.le (rankFactor_pos (by omega)) hd
  have H (e : E) (he : e∈J) : y e/(4*(k:ℝ))≤f e := by
    obtain ⟨hrMax,hSub⟩ := hJ e he
    obtain ⟨v,hve,hvW⟩ : ∃ v∈ed e,v∉W := by
      by_contra! h
      exact hSub (fun v hv=>h v hv)
    have hHalf : (1/2:ℝ)≤q v := by
      have HF := hOutside v hvW
      unfold q
      linarith only [HF]
    have hQ : (1/2:ℝ)≤∑ v∈ed e,q v :=
      hHalf.trans (Finset.single_le_sum (fun v _=>hq v) hve)
    have Hdisc := hD.trans (sampling_discount_le (hr e) hrMax)
    calc
      _ = ((1/(2*(k:ℝ)))*y e)*(1/2) := by ring
      _ ≤ (discount (ed e).card*y e)*(∑ v∈ed e,q v) :=
        mul_le_mul (mul_le_mul_of_nonneg_right Hdisc (hy e)) hQ
          (by norm_num) (mul_nonneg (sampling_discount_nonneg (hr e)) (hy e))
  have HH : (∑ e∈J,y e/(4*(k:ℝ)))≤2*t :=
    (Finset.sum_le_sum H).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun e _ _=>hf e)).trans HCap)
  rw [← Finset.sum_div] at HH
  have Hlast := (div_le_iff₀ (by positivity : 0<4*(k:ℝ))).mp HH
  change (∑ e∈J,y e)≤8*(k:ℝ)*t
  nlinarith only [Hlast]

#print axioms gain_rigidity_outside_short_mass
end
end FKS
