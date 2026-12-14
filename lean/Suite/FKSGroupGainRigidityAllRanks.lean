import Suite.FKSGroupGainRigidityInside
import Suite.FKSGroupGainRigidityShort
import Suite.FKSGroupGainRigidityTwo
import Suite.FKSSamplingPlaneDetection

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem gain_local_larger_rank_mass_sharp (ed : E→Finset V) (x : E→ℝ) (e₀ : E) (k : ℕ)
    (hx : Feasible ed x) (hne : ∀ e,(ed e).Nonempty)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty) (hk : 3≤k) (hk₀ : (ed e₀).card=k)
    (hmin : ∀ e,k≤(ed e).card) (hY : 1-gainRigidityTolerance k≤∑ e,edgeMass ed x e) :
    (∑ e∈Finset.univ.filter (fun e=>k<(ed e).card),edgeMass ed x e)
      ≤12*(k:ℝ)*gainRigidityTolerance k := by
  classical
  let t := gainRigidityTolerance k
  let W := (minRankSet ed k).biUnion ed
  let y := edgeMass ed x
  let H := (Finset.univ : Finset E).filter (fun e=>k<(ed e).card)
  let A := H.filter (fun e=>ed e⊆W)
  let B := H.filter (fun e=>¬ed e⊆W ∧ (ed e).card≤2*k)
  let C := H.filter (fun e=>¬ed e⊆W ∧ 2*k<(ed e).card)
  have HS : (∑ e∈A,y e)+(∑ e∈B,y e)+(∑ e∈C,y e)=∑ e∈H,y e := by
    simp only [A,B,C,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : ed e⊆W
    · simp [h]
    · by_cases hk : (ed e).card≤2*k
      · simp [h,hk,not_lt_of_ge hk]
      · simp [h,hk,lt_of_not_ge hk]
  have HA : (∑ e∈A,y e)≤2*(k:ℝ)*t := by
    apply gain_rigidity_inside_mass ed x e₀ k hx hne hcl hk hk₀ hmin hY
    intro e he
    exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2,(Finset.mem_filter.mp he).2⟩
  have HB : (∑ e∈B,y e)≤8*(k:ℝ)*t := by
    apply gain_rigidity_outside_short_mass ed x e₀ k hx hne hcl hk hk₀ hmin hY
    intro e he
    exact ⟨(Finset.mem_filter.mp he).2.2,(Finset.mem_filter.mp he).2.1⟩
  have HC : (∑ e∈C,y e)≤5*t := by
    apply (gain_rigidity_outside_load ed x e₀ k hx hne hcl hk hk₀ hmin hY).2.2.2
    intro e he
    exact (Finset.mem_filter.mp he).2.2.le
  have ht : 0≤t := (gain_rigidity_small_tolerance k hk).1
  have hkR : (3:ℝ)≤k := by exact_mod_cast hk
  have hD := mul_le_mul_of_nonneg_right (show (5:ℝ)≤2*(k:ℝ) by linarith only [hkR]) ht
  change (∑ e∈H,y e)≤12*(k:ℝ)*t
  linarith only [HS,HA,HB,HC,hD]

/-- Exact local rank-only rigidity (A) for every minimum rank k≥2.
The rank-three-or-higher proof obtains even 13·10⁻⁶/k in place of 64·10⁻⁶/k. -/
theorem gain_local_rigidity_all_ranks (ed : E→Finset V) (x : E→ℝ) (e₀ : E) (k : ℕ)
    (hx : Feasible ed x) (hne : ∀ e,(ed e).Nonempty) (hInj : Function.Injective ed)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty) (hk : 2≤k) (hk₀ : (ed e₀).card=k)
    (hmin : ∀ e,k≤(ed e).card) (hY : 1-gainRigidityTolerance k≤∑ e,edgeMass ed x e) :
    let L := minRankSet ed k
    (∃ P : SupportedPlane (fun e : ↥L => ed e.val) (fun _=>1/(k:ℝ)), P.k=k) ∧
      0≤rankFactor k-∑ e∈L,x e ∧ rankFactor k-∑ e∈L,x e≤64*(1/1000000)/(k:ℝ) := by
  classical
  by_cases hk2 : k=2
  · rw [hk2] at hk₀ hmin hY ⊢
    have HE : gainRigidityTolerance 2=(1/10^6:ℝ)/(2:ℝ)^3 := by norm_num [gainRigidityTolerance]
    rw [HE] at hY
    obtain ⟨HP,HB,HC⟩ := gain_local_rigidity_min_rank_two ed x e₀ hne hx hInj hcl hk₀ hmin hY
    refine ⟨?_,HB,?_⟩
    · simpa only [Nat.cast_ofNat] using HP
    · norm_num at HC ⊢
      linarith only [HC]
  let t := gainRigidityTolerance k
  let L := minRankSet ed k
  let H := Finset.univ.filter (fun e=>k<(ed e).card)
  let y := edgeMass ed x
  let Y := ∑ e,y e
  have hk3 : 3≤k := by omega
  have hkR : (3:ℝ)≤k := by exact_mod_cast hk3
  have hK0 : (0:ℝ)<k := by linarith only [hkR]
  have hRp := rankFactor_pos (show 1≤k by omega)
  have hR : rankFactor k≤k := by
    have H := (div_le_one hK0).mpr (by linarith only [hkR] : (1:ℝ)≤k)
    unfold rankFactor
    linarith only [H]
  obtain ⟨ht,_,_,ht3⟩ := gain_rigidity_small_tolerance k hk3
  change 0≤t at ht
  change (k:ℝ)^3*t=1/1000000 at ht3
  change 1-t≤Y at hY
  have hY1 : Y≤1 := clique_mass_le_one ed x hne hx hcl
  have hYeq : (∑ e∈L,y e)+(∑ e∈H,y e)=Y := gain_rigidity_rank_partition ed x k hmin
  have HT := gain_local_larger_rank_mass_sharp ed x e₀ k hx hne hcl hk3 hk₀ hmin hY
  change (∑ e∈H,y e)≤12*(k:ℝ)*t at HT
  have hLlo : 1-t-12*(k:ℝ)*t≤∑ e∈L,y e := by linarith only [hY,hYeq,HT]
  have hLup : (∑ e∈L,y e)≤1 := by
    have hh : 0≤∑ e∈H,y e :=
      Finset.sum_nonneg (fun e _=>mul_nonneg (sampling_discount_nonneg (hne e).card_pos) (hx.1 e))
    linarith only [hY1,hYeq,hh]
  have hLX : (∑ e∈L,y e)=(∑ e∈L,x e)/rankFactor k := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e he
    have hKe : (ed e).card=k := (Finset.mem_filter.mp he).2
    simp only [y,edgeMass,hKe,discount,one_div,div_eq_mul_inv,mul_comm,mul_one]
  rw [hLX] at hLlo hLup
  have hβ0 : 0≤rankFactor k-∑ e∈L,x e := by
    have h := (div_le_one hRp).mp hLup
    linarith only [h]
  have hβ : rankFactor k-∑ e∈L,x e≤13*(1/1000000)/(k:ℝ) := by
    have h := (le_div_iff₀ hRp).mp hLlo
    calc
      _ ≤ (t+12*(k:ℝ)*t)*rankFactor k := by nlinarith only [h]
      _ ≤ (13*(k:ℝ)*t)*(k:ℝ) := by
        have HT' := mul_le_mul_of_nonneg_right (show (1:ℝ)≤k by linarith only [hkR]) ht
        exact mul_le_mul (by linarith only [HT']) hR hRp.le (by positivity)
      _ = _ := by
        apply (eq_div_iff hK0.ne').mpr
        nlinarith only [ht3]
  have hβ' : rankFactor k-∑ e∈L,x e<1/(k:ℝ) :=
    hβ.trans_lt (div_lt_div_of_pos_right (by norm_num) hK0)
  have hLarge : (k:ℝ)-1<∑ e∈L,x e := by unfold rankFactor at hβ'; linarith only [hβ']
  let ed' (e : ↥L) := ed e.val
  let x' (e : ↥L) := x e.val
  have hFeas : Feasible ed' x' := plane_finset_restricted_feasible ed x L hx
  have hX' : (k:ℝ)-1<∑ e : ↥L,x' e := by
    rw [← Finset.sum_subtype L (fun _=>Iff.rfl) x]
    exact hLarge
  have hp : ∃ P : SupportedPlane ed' (fun _=>1/(k:ℝ)),P.k=k :=
    uniform_large_clique_is_plane ed' x' k hk (fun e=>(Finset.mem_filter.mp e.property).2)
      (fun e f=>hcl e.val f.val) (fun e f h=>Subtype.ext (hInj h)) hFeas hX'
  refine ⟨hp,hβ0,hβ.trans ?_⟩
  exact div_le_div_of_nonneg_right (by norm_num) hK0.le

#print axioms gain_local_rigidity_all_ranks
end
end FKS
