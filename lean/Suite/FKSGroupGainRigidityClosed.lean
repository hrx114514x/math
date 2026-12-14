import Suite.FKSGroupGainRigidityAllRanks
import Suite.FKSGroupGainPlaneRecursive
import Suite.FKSEqualityPlaneReindex

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
noncomputable section

/-- The original subset-level rank-only detector premise follows
directly from (A), on the restriction to the offending clique. -/
theorem gain_rank_rigidity_certificate : GainRankRigidityCertificate := by
  classical
  intro V E dv fv de fe ed x hx hxp hRank hNo
  have hi : Function.Injective ed := positive_basic_no_parallel ed x hx hxp
  unfold gainResidualCliqueGap at hNo
  push_neg at hNo
  obtain ⟨Q,_,hcl,e₀,he₀,hmin,hY⟩ := hNo
  let T₀ := ↥Q
  let ed' (e : T₀) := ed e.val
  let x' (e : T₀) := x e.val
  let k := (ed e₀).card
  have hk : 2≤k := hRank e₀
  have hne (e : T₀) : (ed' e).Nonempty :=
    Finset.card_pos.mp ((by decide : 0<2).trans_le (hRank e.val))
  have hc (e f : T₀) : (ed' e∩ed' f).Nonempty := by
    by_cases H : e.val=f.val
    · change (ed e.val∩ed f.val).Nonempty
      rw [H,Finset.inter_self]
      exact hne f
    · exact Finset.not_disjoint_iff_nonempty_inter.mp (hcl e.val e.property f.val f.property H)
  have hK' (e : T₀) : k≤(ed' e).card := hmin e.val e.property
  have hY' : 1-gainRigidityTolerance k≤∑ e : T₀,edgeMass ed' x' e := by
    change 1-gainRigidityTolerance k≤∑ e : T₀,edgeMass ed x e.val
    rw [← Finset.sum_subtype Q (fun _=>Iff.rfl) (edgeMass ed x)]
    have HE : (1/10^6:ℝ)=1/1000000 := by norm_num
    rw [HE] at hY
    exact hY.le
  obtain ⟨⟨P,hPk⟩,hB0,hB⟩ := gain_local_rigidity_all_ranks ed' x' ⟨e₀,he₀⟩ k
    (plane_finset_restricted_feasible ed x Q hx.1) hne (fun _ _ H=>Subtype.ext (hi H))
    hc hk rfl hK' hY'
  let S := Q.filter (fun e=>(ed e).card=k)
  let T := minRankSet ed' k
  let A : ↥S ≃ ↥T :=
    { toFun := fun e => ⟨⟨e.val,(Finset.mem_filter.mp e.property).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp e.property).2⟩⟩
      invFun := fun e => ⟨e.val.val,Finset.mem_filter.mpr
        ⟨e.val.property,(Finset.mem_filter.mp e.property).2⟩⟩
      left_inv := fun _=>Subtype.ext rfl
      right_inv := fun _=>Subtype.ext (Subtype.ext rfl) }
  have Hsum : (∑ e∈T,x' e)=∑ e∈S,x e := by
    have hA : (∑ e : ↥S,x e.val)=∑ e : ↥T,x' e.val := Fintype.sum_equiv A _ _ (fun e=>rfl)
    rw [Finset.sum_subtype T (fun _=>Iff.rfl) x',Finset.sum_subtype S (fun _=>Iff.rfl) x]
    exact hA.symm
  change 0≤rankFactor k-∑ e∈T,x' e at hB0
  change rankFactor k-∑ e∈T,x' e≤64*(1/1000000)/(k:ℝ) at hB
  rw [Hsum] at hB0 hB
  refine ⟨S,k,P.reindex _ _ A,hPk,hB0,?_⟩
  convert hB using 1 <;> ring

/-- Original rank-only improved law on any positive basic
rank-at-least-two support with its rational basic coordinates.
The geometry, stable comparison, actual sampler, and restoration
are all discharged; no geometric or analytic premise remains. -/
theorem gain_basic_rank_only_closed
    {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    (ed : E→Finset V) (x : E→ℝ) (xq : E→ℚ)
    (hq : ∀ e,(xq e:ℝ)=x e)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hxp : ∀ e,0<x e) (hr : ∀ e,2≤(ed e).card) :
    ∃ law,Law ed law ∧ ∀ e,noPlaneGainCoefficient (1/10^28) ed x e*x e≤marginal law e :=
  gain_basic_recursive_law gain_rank_rigidity_certificate V E ed x xq hq hx hxp hr

#print axioms gain_rank_rigidity_certificate
#print axioms gain_basic_rank_only_closed
end
end FKS
