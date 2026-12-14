import Suite.FKSGroupGainRigidityCrossPenalty

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def gainRigidityTolerance (k : ℕ) : ℝ := (1/1000000)/(k:ℝ)^3

theorem gain_rigidity_small_tolerance (k : ℕ) (hk : 3≤k) :
    let t := gainRigidityTolerance k
    0≤t ∧ t≤1/1000000 ∧ (k:ℝ)^2*t≤1/3000000 ∧ (k:ℝ)^3*t=1/1000000 := by
  intro t
  have hK : (3:ℝ)≤k := by exact_mod_cast hk
  have hKp : (0:ℝ)<k := by linarith only [hK]
  have hK3 : (0:ℝ)<(k:ℝ)^3 := by positivity
  have ht : 0≤t := div_nonneg (by norm_num) hK3.le
  have hT : (k:ℝ)^3*t=1/1000000 := by
    unfold t gainRigidityTolerance
    field_simp [hKp.ne'] <;> ring
  have hI : (1:ℝ)≤(k:ℝ)^3 := by
    have X := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) (by linarith only [hK] : (1:ℝ)≤k) 3
    simpa using X
  have hK₂ : 3*((k:ℝ)^2*t)≤(k:ℝ)^3*t := by
    have H := mul_le_mul_of_nonneg_right hK (show 0≤(k:ℝ)^2*t by positivity)
    nlinarith only [H]
  have H := mul_le_mul_of_nonneg_right hI ht
  exact ⟨ht,by linarith only [H,hT],by linarith only [hK₂,hT],hT⟩

theorem gain_rigidity_rank_partition (ed : E→Finset V) (x : E→ℝ) (k : ℕ)
    (hmin : ∀ e,k≤(ed e).card) :
    let L := minRankSet ed k
    let H := (Finset.univ : Finset E).filter (fun e=>k<(ed e).card)
    let y := edgeMass ed x
    (∑ e∈L,y e)+(∑ e∈H,y e)=∑ e,y e := by
  classical
  intro L H y
  simp only [L,H,minRankSet,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : (ed e).card=k
  · simp [h]
  · have h' := lt_of_le_of_ne (hmin e) (Ne.symm h)
    simp [h,h']

/-- Coarse mass and point-load conclusions of (B), obtained with
the original quantitative tolerance and the actual min-rank union. -/
theorem gain_rigidity_outside_load (ed : E→Finset V) (x : E→ℝ) (e₀ : E) (k : ℕ)
    (hx : Feasible ed x) (hne : ∀ e,(ed e).Nonempty)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty) (hk : 3≤k) (hk₀ : (ed e₀).card=k)
    (hmin : ∀ e,k≤(ed e).card) (hY : 1-gainRigidityTolerance k≤∑ e,edgeMass ed x e) :
    let L := minRankSet ed k
    let H := (Finset.univ : Finset E).filter (fun e=>k<(ed e).card)
    let W := L.biUnion ed
    let y := edgeMass ed x
    (99/100:ℝ)≤(∑ e∈L,y e) ∧ (∑ e∈H,x e)≤16/1000000 ∧
      (∀ v∉W,(∑ e∈vertexRow ed v,x e)≤16/1000000) ∧
      (∀ J : Finset E,(∀ e∈J,2*k≤(ed e).card)→(∑ e∈J,y e)≤5*gainRigidityTolerance k) := by
  classical
  intro L H W y
  let t := gainRigidityTolerance k
  let Y := ∑ e,y e
  obtain ⟨ht,ht',ht2,ht3⟩ := gain_rigidity_small_tolerance k hk
  change 0≤t at ht
  change t≤1/1000000 at ht'
  change (k:ℝ)^2*t≤1/3000000 at ht2
  change (k:ℝ)^3*t=1/1000000 at ht3
  change 1-t≤Y at hY
  have ht₁ : t≤1/12 := ht'.trans (by norm_num)
  have hY0 : 0<Y := by linarith only [hY,ht']
  have hY1 : Y≤1 := clique_mass_le_one ed x hne hx hcl
  have hkR : (3:ℝ)≤k := by exact_mod_cast hk
  have hr (e : E) : 1≤(ed e).card := (hne e).card_pos
  have hy (e : E) : 0≤y e := mul_nonneg (sampling_discount_nonneg (hr e)) (hx.1 e)
  have hSplit : (∑ e∈L,y e)+(∑ e∈H,y e)=Y := gain_rigidity_rank_partition ed x k hmin
  have hTail := gain_local_larger_rank_mass ed x e₀ hne hx hcl k hk hk₀ hmin t ht ht₁ hY
  change (∑ e∈H,y e/Y)≤12*(k:ℝ)^2*t at hTail
  rw [← Finset.sum_div] at hTail
  have hYT : (∑ e∈H,y e)≤12*(k:ℝ)^2*t :=
    ((div_le_iff₀ hY0).mp hTail).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hY1 (show 0≤12*(k:ℝ)^2*t by positivity))
  have hYTL : 99/100≤∑ e∈L,y e := by linarith only [hSplit,hY,hYT,ht',ht2]
  have hBudget := (gain_local_initial_normalized_budget ed x e₀ k t hx hne hcl hk hk₀ hmin ht ht₁ hY).2.2.2
  have hUn := (gain_rigidity_terms_nonneg ed x hx hne).2
  have hB : gainRigidityRankLoss ed x≤2*t := by linarith only [hBudget,hUn]
  have hHigh (e : E) (he : e∈H) : k<(ed e).card := (Finset.mem_filter.mp he).2
  have hRankTail (J : Finset E) (hJ : ∀ e∈J,k<(ed e).card) :
      (∑ f∈J,rankExcess k (ed f).card*y f)≤(5/2)*t := by
    let Q := ∑ f∈J,rankExcess k (ed f).card*y f
    have hQ : 0≤Q := Finset.sum_nonneg fun f _=>mul_nonneg (rankExcess_nonneg (by omega) (hr f)) (hy f)
    have HC : (∑ e∈L,y e)*Q≤2*t := (gain_minimal_rank_cross_penalty ed x k J hx hne hJ).trans hB
    have HL := mul_le_mul_of_nonneg_right hYTL hQ
    change Q≤_
    linarith only [HL,HC,ht]
  have hExpH : (∑ f∈H,(rankFactor (ed f).card/rankFactor k-1)*y f)≤5*(k:ℝ)*t := by
    calc
      _ ≤ ∑ f∈H,(2*(k:ℝ))*(rankExcess k (ed f).card*y f) := by
        apply Finset.sum_le_sum
        intro e he
        have HH := mul_le_mul_of_nonneg_right (gain_rank_spread_applies k (ed e).card hk (hHigh e he)).2 (hy e)
        nlinarith only [HH]
      _ ≤ (2*(k:ℝ))*((5/2)*t) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hRankTail H hHigh) (by positivity)
      _ = _ := by ring
  have hEt : (∑ e∈H,x e)=rankFactor k*((∑ e∈H,y e)+
      (∑ e∈H,(rankFactor (ed e).card/rankFactor k-1)*y e)) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    have H1 : rankFactor (ed e).card*y e=x e := by
      unfold y edgeMass discount
      field_simp [(rankFactor_pos (hr e)).ne']
    have H2 : rankFactor k*(y e+(rankFactor (ed e).card/rankFactor k-1)*y e)
        =rankFactor (ed e).card*y e := by
      field_simp [(rankFactor_pos (show 1≤k by omega)).ne'] <;> ring
    rw [H2,H1]
  have hKf : rankFactor k≤k := by
    have H : (1:ℝ)/(k:ℝ)≤1 := (div_le_one (by linarith only [hkR])).mpr (by linarith only [hkR])
    unfold rankFactor
    linarith only [H]
  have hXt : (∑ e∈H,x e)≤16/1000000 := by
    rw [hEt]
    calc
      _ ≤ rankFactor k*(12*(k:ℝ)^2*t+5*(k:ℝ)*t) :=
        mul_le_mul_of_nonneg_left (add_le_add hYT hExpH) (rankFactor_pos (by omega)).le
      _ ≤ (k:ℝ)*(12*(k:ℝ)^2*t+5*(k:ℝ)*t) := mul_le_mul_of_nonneg_right hKf (by positivity)
      _ ≤ _ := by nlinarith only [ht2,ht3]
  refine ⟨hYTL,hXt,?_,?_⟩
  · intro v hv
    apply (Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _=>hx.1 e)).trans hXt
    intro e he
    have hvE := (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne (hmin e) ?_⟩
    intro h
    exact hv (Finset.mem_biUnion.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm⟩,hvE⟩)
  · intro J hJ
    have hG := hRankTail J (fun e he=>by have := hJ e he; omega)
    have HBound : (∑ e∈J,(1/2:ℝ)*y e)≤∑ e∈J,rankExcess k (ed e).card*y e :=
      Finset.sum_le_sum fun e he=>mul_le_mul_of_nonneg_right (gain_double_rank_excess k _ hk (hJ e he)) (hy e)
    rw [← Finset.mul_sum] at HBound
    change (∑ e∈J,y e)≤5*t
    linarith only [hG,HBound]

#print axioms gain_rigidity_outside_load
end
end FKS
