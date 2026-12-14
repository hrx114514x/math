import Suite.FKSEqualitySaturatedClique
import Suite.FKSEqualityHittingLine
import Suite.FKSEqualityBasicPlane
import Suite.MatroidV10RyserSupport

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem uniform_fractional_plane_weights
    (ed : E → Finset V) (k : ℕ) (hk : 2 ≤ k)
    (hK : ∀ e, (ed e).card=k) (hC : ∀ e f,(ed e ∩ ed f).Nonempty)
    (hN : Fintype.card E=k*(k-1)+1) (x : E → ℝ) (hx : Feasible ed x)
    (hm : (∑ e,x e)=rankFactor k) :
    ∀ e, x e=1/(k:ℝ) := by
  classical
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have Hneu (e : E) := intersecting_uniform_edge_pressure ed x k hx hK hC e
  have HC (e : E) : x e ≤ 1/(k:ℝ) := by
    have H := Hneu e
    rw [hm] at H
    have HE : (1 / (k:ℝ))*((k:ℝ)-1) = 1-1/(k:ℝ) := by
      field_simp
    apply (le_of_mul_le_mul_right _ (show 0 < (k:ℝ)-1 by linarith only [h2]))
    rw [HE,mul_comm (x e)]
    unfold rankFactor at H
    linarith only [H]
  have HT : (∑ _e : E, (1/(k:ℝ))) = rankFactor k := by
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hN,Nat.cast_add,
      Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,rankFactor]
    field_simp
    ring
  intro e
  apply le_antisymm (HC e)
  by_contra! hl
  have H := Finset.sum_lt_sum (s:=(Finset.univ : Finset E))
    (fun f _ => HC f) ⟨e,Finset.mem_univ _,hl⟩
  rw [HT,hm] at H
  exact (lt_irrefl _) H

/-- Saturation of the discounted mass forces a whole incidence plane,
    even though the original weights on just this clique need not be
    assumed basic. A positive extreme sub-support first supplies a
    plane; hitting every one of its lines forces no further full-rank
    edges, because the original supports are distinct. -/
theorem saturated_injective_clique_is_plane (ed : E → Finset V) (x : E → ℝ)
    (e₀ : E) (hmin : 2 ≤ (ed e₀).card) (hlo : ∀ e, (ed e₀).card ≤ (ed e).card)
    (hinj : Function.Injective ed) (hx : Feasible ed x) (hpos : ∀ e, 0 < x e)
    (hcl : ∀ e f,(ed e ∩ ed f).Nonempty) (hy : (∑ e, edgeMass ed x e)=1) :
    let k := (ed e₀).card
    (∀ e, (ed e).card=k) ∧ (∀ e, x e=1/(k:ℝ)) ∧
    Fintype.card E=k*(k-1)+1 ∧ (usedVertices ed).card=k*(k-1)+1 ∧
    (∀ e f, e ≠ f → (ed e ∩ ed f).card=1) ∧
    (∀ v, v ∈ usedVertices ed → (vertexRow ed v).card=k ∧
      MatroidBounds.rankLoad x (vertexRow ed v)=1) ∧
    (∀ v w, v ∈ usedVertices ed → w ∈ usedVertices ed → v ≠ w →
      ∃! e, v ∈ ed e ∧ w ∈ ed e) := by
  classical
  let k := (ed e₀).card
  have hk : 2 ≤ k := hmin
  obtain ⟨hK,hM⟩ := saturated_clique_uniform ed x e₀ hlo hmin hx hpos hcl hy
  change (∀ e, (ed e).card=k) at hK
  change (k:ℝ)-1 < ∑ e,x e at hM
  have he (e : E) : (ed e).Nonempty := Finset.card_pos.mp (by rw [hK]; omega)
  obtain ⟨z,hz,hZ⟩ := MatroidBounds.frac_exists_extreme_large_sum ed he _ ⟨x,hx,hM⟩
  obtain ⟨hr,hsum⟩ := MatroidBounds.restrict_extreme_to_positive_support ed z hz
  let Z := {e : E // 0 < z e}
  let edges (e : Z) : Finset V := ed e.val
  let xZ (e : Z) : ℝ := z e.val
  change xZ ∈ (fracSet edges).extremePoints ℝ at hr
  change (∑ e : Z,xZ e) = ∑ e,z e at hsum
  have HH := basic_uniform_has_projective_incidence edges xZ k hk (fun e => hK e.val)
    (fun e f => hcl e.val f.val) hr (fun e => e.property) (hsum ▸ hZ)
  obtain ⟨_,hN,_,hI,hD,hU⟩ := HH
  have hp (e : E) : 0 < z e := by
    obtain ⟨f,hf⟩ := projective_k_hit_set_is_line edges k hk (fun e => hK e.val)
      hN hI (fun v hv => (hD v hv).1) hU (ed e) (hK e).le (fun f => hcl e f.val)
    have he := hinj hf
    exact he ▸ f.property
  obtain ⟨_,hn,hu,hi,hd,huniq⟩ :=
    basic_uniform_has_projective_incidence ed z k hk hK hcl hz hp hZ
  have Hsum : (∑ e,x e)=rankFactor k := by
    have H := hy
    simp_rw [edgeMass,hK,← Finset.mul_sum] at H
    have hRf := rankFactor_pos (by omega : 1 ≤ k)
    have HE : (∑ e,x e)/rankFactor k=1 := by
      simpa [discount,div_eq_mul_inv,mul_comm] using H
    simpa using (div_eq_iff hRf.ne').mp HE
  have hx' := uniform_fractional_plane_weights ed k hk hK hcl hn x hx Hsum
  refine ⟨hK,hx',hn,hu,hi,fun v hv => ⟨(hd v hv).1,?_⟩,huniq⟩
  simp_rw [MatroidBounds.rankLoad,hx',Finset.sum_const,nsmul_eq_mul,(hd v hv).1]
  have Hn : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  field_simp

#print axioms uniform_fractional_plane_weights
#print axioms saturated_injective_clique_is_plane
end
end FKS
