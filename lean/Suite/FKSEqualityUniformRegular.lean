import Suite.FKSEqualityUniformMass
import Suite.MatroidV10RyserDegree

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Actual incidence regularity in the basic uniform high-mass case.
This is the counting-and-uniqueness half of the projective-plane proof. -/
theorem uniform_intersecting_basic_regular
    (ed : E → Finset V) (x : E → ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hEd : ∀ e, (ed e).card = k) (hcl : ∀ e f, (ed e ∩ ed f).Nonempty)
    (hext : x ∈ (fracSet ed).extremePoints ℝ) (hpos : ∀ e, 0 < x e)
    (hbig : (k:ℝ)-1 < ∑ e, x e) :
    (∀ e, x e = 1/(k:ℝ)) ∧
      Fintype.card {v : V // MatroidBounds.rankLoad x (vertexRow ed v) = 1} = Fintype.card E ∧
      ∀ v, (vertexRow ed v).Nonempty → (vertexRow ed v).card = k ∧
        MatroidBounds.rankLoad x (vertexRow ed v) = 1 := by
  classical
  let T : Type := {v : V // MatroidBounds.rankLoad x (vertexRow ed v)=1}
  let U := Finset.univ.filter (fun v : V => MatroidBounds.rankLoad x (vertexRow ed v)=1)
  have hx : Feasible ed x := hext.1
  have hext' (y z : E → ℝ) (hy : Feasible ed y) (hz : Feasible ed z)
      (H : ∀ e, x e = (y e+z e)/2) : y=x ∧ z=x := by
    have hs : x ∈ openSegment ℝ y z := by
      refine ⟨(1/2:ℝ),(1/2:ℝ),by norm_num,by norm_num,by norm_num,?_⟩
      funext e
      have HE := H e
      change (1/2:ℝ)*y e+(1/2:ℝ)*z e=x e
      linarith only [HE]
    exact hext.2 hy hz hs
  have hsmall (e : E) : ((k-1 : ℕ):ℝ)*x e < 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,mul_comm]
    have H := intersecting_uniform_fractional_cap ed x k hx hk hEd hcl hbig e
    have H' : (2:ℝ) ≤ k := by exact_mod_cast hk
    exact (lt_div_iff₀ (by linarith only [H'])).mp H
  obtain ⟨hCard,hUsed⟩ := MatroidBounds.positive_extreme_rows_cover_all_nonisolated
    ed x k (by omega) hEd hx hpos hext' hsmall
  have hU : U.card = Fintype.card E := by
    rw [← hCard]
    simp [U,Fintype.card_subtype]
  have hSum : (∑ v : V,(vertexRow ed v).card) = k*Fintype.card E := by
    simp [MatroidBounds.sum_edge_degrees,hEd,Nat.mul_comm]
  have hlow (v : V) (hv : v ∈ U) : k ≤ (vertexRow ed v).card := by
    apply tight_uniform_point_degree ed x k hk (intersecting_uniform_fractional_cap ed x k hx hk hEd hcl hbig)
    exact (Finset.mem_filter.mp hv).2
  have hHigh : (∑ v ∈ U, (vertexRow ed v).card) ≤ k*Fintype.card E := by
    rw [← hSum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => Nat.zero_le _)
  have hExact (v : V) (hv : v ∈ U) : (vertexRow ed v).card = k := by
    apply le_antisymm _ (hlow v hv)
    by_contra! hh
    have H := Finset.sum_lt_sum (s:=U) (f := fun _ => k)
      (fun v' hv' => hlow v' hv') ⟨v,hv,hh⟩
    simp [hU,Nat.mul_comm] at H
    omega
  let y : E → ℝ := fun _ => 1/(k:ℝ)
  have hRows (v : T) :
      MatroidBounds.rankLoad x (vertexRow ed v.1) =
      MatroidBounds.rankLoad y (vertexRow ed v.1) := by
    rw [v.2]
    have hv : v.1 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,v.2⟩
    unfold MatroidBounds.rankLoad y
    rw [Finset.sum_const,nsmul_eq_mul,hExact v.1 hv]
    have hn : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp
  have hxy := feasible_active_injective ed x hext hpos (funext hRows)
  refine ⟨fun e => congrFun hxy e,hCard,fun v hv => ?_⟩
  have ht := hUsed v hv
  exact ⟨hExact v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩),ht⟩

#print axioms uniform_intersecting_basic_regular
end
end FKS
