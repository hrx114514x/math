import Suite.MatroidV22SparseStabilityEndpoint

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C] [Nonempty E]

/-- Exact Sparse Theorem 8 from an attained hull point and a normalized positive supporting objective. -/
theorem sparse_exact_quantitative_stability
    (M : SparseExactModel E C B) (d : ℕ) (hd : 10^10≤d+1)
    (hK : Fintype.card C=d+1) (x q : E→ℝ) (hx : x∈commonRankSet M.r)
    (hxP : ∀ e,0<x e) (hq : ∀ e,0<q e)
    (δ : ℝ) (hδ : 0≤δ ∧ δ≤1)
    (w : Finset E→ℝ) (hw : Critical.Law (commonRankIndependent M.r) w)
    (hMarg : ∀ e,Critical.marginal w e=x e/((d:ℝ)-δ))
    (hOpt : ∀ S,commonRankIndependent M.r S → rankLoad q S≤1)
    (hValue : Critical.objective q x=(d:ℝ)-δ) :
    let k := (d:ℝ)+1
    let X := rankLoad x Finset.univ
    ∃ (P T J : Finset E) (Q : E→Finset E)
      (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (ed : E→Finset V) (col : V→C) (slot : C→E→Option V),
      let U := J.biUnion Q
      let used (g : E) := (Q g).biUnion ed
      let lines (g : E) := (Q g).image ed
      let target (l : Finset V) := if l∈J.biUnion lines then 1/(d:ℝ) else 0
      commonRankIndependent M.r P ∧ T⊆U ∧ Disjoint P T ∧
      (P.card:ℝ)≤2*10^9*δ*X/k^2 ∧
      rankLoad x (Finset.univ\T)≤10000*k*δ*X ∧
      (∑ l : Finset V,|rankLoad x (T.filter (fun e => ed e=l))-target l|)≤10000*δ*X ∧
      Set.PairwiseDisjoint (↑J : Set E) used ∧
      (∀ g∈J,(lines g).card=d*d) ∧
      (∀ g∈J,∀ l∈lines g,∀ m∈lines g,l≠m → (l∩m).card=1) ∧
      (∀ g∈J,∀ c,((used g).filter (fun v => col v=c)).card=d) ∧
      (∀ g∈J,∀ v∈used g,∀ w∈used g,col v≠col w → ∃! l,l∈lines g ∧ v∈l ∧ w∈l) ∧
      (∀ c a,a∈U → ∃ v,slot c a=some v ∧ v∈ed a ∧ col v=c) ∧
      (∀ c S,S⊆T → finiteContractRank (M.r c) P S=(S.image (slot c)).card) := by
  classical
  let τ := (d:ℝ)-δ
  have hd' : (2:ℝ)≤d := by exact_mod_cast (show 2≤d by omega)
  have hτ : 0<τ := by dsimp [τ]; linarith [hδ.2]
  have hMean : (∑ m : Finset E,w m*Critical.matchingScore q m)=1 := by
    rw [Critical.mean_matchingScore]
    have hh : Critical.objective q (Critical.marginal w)=(Critical.objective q x)/τ := by
      unfold Critical.objective
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro e _
      rw [hMarg e,mul_div_assoc]
    rw [hh,hValue,div_self hτ.ne']
  have hSupp (m : Finset E) (hm : 0<w m) : rankLoad q m=1 := by
    refine le_antisymm (hOpt m (hw.2.2 m hm)) ?_
    apply le_of_not_gt
    intro hn
    have hLt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Finset E)))
      (f := fun S => w S*Critical.matchingScore q S) (g := fun S => w S*(1:ℝ))
      (fun S _ => by
        by_cases hp : 0<w S
        · exact mul_le_mul_of_nonneg_left (hOpt S (hw.2.2 S hp)) (hw.1 S)
        · have hh : w S=0 := le_antisymm (le_of_not_gt hp) (hw.1 S)
          simp [hh]) ⟨m,Finset.mem_univ _,mul_lt_mul_of_pos_left hn hm⟩
    rw [hMean,← Finset.sum_mul,hw.2.1,one_mul] at hLt
    exact (lt_irrefl _) hLt
  let U := (Finset.univ : Finset (Finset E)).filter (fun A => 0<w A)
  let Ω := {A // A∈U}
  letI : Fintype Ω := Fintype.ofFinset U (fun _ => Iff.rfl)
  let S (o : Ω) := o.val
  let μ (o : Ω) := w o.val
  have hYzero (I : Finset E) (hI : I∉U) : w I=0 := le_antisymm (le_of_not_gt (fun hh =>
    hI (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))) (hw.1 I)
  have hMass : ∑ o : Ω,μ o=1 := by
    rw [← Finset.attach_eq_univ (s := U)]
    change (∑ o∈U.attach,w o.val)=1
    rw [Finset.sum_attach U w]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun I _ hI => hYzero I hI)).trans hw.2.1
  have hM (a : E) : (∑ o∈Finset.univ.filter (fun o => a∈S o),μ o)=x a/τ := by
    rw [Finset.sum_filter,← Finset.attach_eq_univ (s := U)]
    change (∑ o∈U.attach,(fun I : Finset E => if a∈I then w I else 0) o.val)=_
    rw [Finset.sum_attach U (fun I : Finset E => if a∈I then w I else 0)]
    have hh := (Finset.sum_subset (Finset.subset_univ _) (fun I _ hI => by rw [hYzero I hI]; split <;> rfl)).trans
      (hMarg a)
    exact hh
  have hS (o : Ω) : commonRankIndependent M.r (S o) := hw.2.2 o.val (Finset.mem_filter.mp o.property).2
  have hSO (o : Ω) (T : Finset E) (hT : commonRankIndependent M.r T) :
      rankLoad q T≤rankLoad q (S o) := (hOpt T hT).trans_eq (hSupp o.val (Finset.mem_filter.mp o.property).2).symm
  exact sparse_exact_quantitative_stability_from_attained_law M d hd hK x q hx hxP hq
    μ (fun o => hw.1 o.val) hMass S hS hSO δ hδ hM

#print axioms sparse_exact_quantitative_stability
end
end MatroidBounds
