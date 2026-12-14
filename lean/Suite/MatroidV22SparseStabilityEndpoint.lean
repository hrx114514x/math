import Suite.MatroidV22SparseStabilityActualRepair
import Suite.MatroidV22SparseStabilitySelectActual
import Suite.MatroidV22SparseStabilityDiscard

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B Ω : Type} [Fintype E] [Fintype C] [Fintype B] [Fintype Ω]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C] [Nonempty E]

/-- Exact Sparse Theorem 8 from its attained optimal law, with concrete
absolute constants. Every rank-repaired color is a real direct sum of
rank-one slots; the retained support is housed in the proved disjoint
truncated-plane incidence components, with omissions and duplicates. -/
theorem sparse_exact_quantitative_stability_from_attained_law
    (M : SparseExactModel E C B) (d : ℕ) (hd : 10^10≤d+1)
    (hK : Fintype.card C=d+1) (x q : E→ℝ) (hx : x∈commonRankSet M.r)
    (hxP : ∀ e,0<x e) (hq : ∀ e,0<q e)
    (μ : Ω→ℝ) (hμ : ∀ o,0≤μ o) (hμ1 : ∑ o : Ω,μ o=1)
    (S : Ω→Finset E) (hS : ∀ o,commonRankIndependent M.r (S o))
    (hOpt : ∀ o T,commonRankIndependent M.r T → rankLoad q T≤rankLoad q (S o))
    (δ : ℝ) (hδ : 0≤δ ∧ δ≤1)
    (hMarg : ∀ e,(∑ o∈Finset.univ.filter (fun o => e∈S o),μ o)=x e/((d:ℝ)-δ)) :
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
  dsimp only
  let k : ℝ := (d:ℝ)+1
  let X := rankLoad x Finset.univ
  let Y := δ*X
  have hX : 0<X := Finset.sum_pos (fun e _ => hxP e) Finset.univ_nonempty
  have hY : 0≤Y := mul_nonneg hδ.1 hX.le
  have hk : (10^10:ℝ)≤k := by dsimp [k]; exact_mod_cast hd
  have hk0 : 0<k := by linarith
  have hd2 : 2≤d := by omega
  obtain ⟨o,D,z,Q,B',hP,hD,hB,hz,hPart,hDis,hQB,hQ,hMeet,hUp,hSumD,hSumB,hCap,hLoss⟩ :=
    sparse_stability_choose_actual_sample M d hd hK x q hx hxP hq hX μ hμ hμ1 S hS hOpt δ hδ hMarg
  let G := S o\D.P
  let U := sparseLiteralClosure M.r D.P
  let Δ (g : E) := (d:ℝ)-rankLoad z (Q g)
  let J := G.filter (fun g => Δ g<1/(2*(d:ℝ)-1))
  have hJG : J⊆G := Finset.filter_subset _ _
  have hDisQ : Set.PairwiseDisjoint (↑G : Set E) Q := fun i hi j hj hn =>
    Finset.disjoint_of_subset_left Finset.subset_union_left
      (Finset.disjoint_of_subset_right Finset.subset_union_left (hDis hi hj hn))
  have hδg (g : E) (hg : g∈G) : 0≤Δ g := sub_nonneg.mpr (hUp g hg)
  have hSelect (g : E) (hg : g∈J) : 0≤Δ g ∧ Δ g<1/(2*(d:ℝ)-1) :=
    ⟨hδg g (hJG hg),(Finset.mem_filter.mp hg).2⟩
  have hCover : (Finset.univ : Finset E)⊆U∪G.biUnion B'∪G.biUnion Q := by
    intro e he
    by_cases h : e∈U
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · have he' : e∈Finset.univ\U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩
      rw [hPart] at he'
      obtain ⟨g,hg,ha⟩ := Finset.mem_biUnion.mp he'
      rcases Finset.mem_union.mp ha with hb|hb
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g,hg,hb⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g,hg,hb⟩))
  have hDrop := sparse_stability_initial_discard Finset.univ U G Q B' x hx.1 Δ (d:ℝ) k (D.P.card:ℝ)
    (by have hd' : (2:ℝ)≤d := by exact_mod_cast hd2
        linarith) hk0.le hδg hCover D.closure_le hCap
  obtain ⟨V,hFV,hDV,ed,col,slot,T,hT,hUsed,hLine,hInt,hPt,hPairs,hSlots,hRank,hDrop',hErr⟩ :=
    sparse_stability_actual_residual_repair M.r M.hr D.P J Q
      (fun i hi j hj hn => hDisQ (hJG hi) (hJG hj) hn)
      d hd2 hK z x hz.box hz.ranks
      (fun g hg e he => (hQ g (hJG hg) e he).2)
      (fun g hg => hMeet g (hJG hg)) Δ hSelect
      (fun g hg => by unfold Δ; ring)
  letI : Fintype V := hFV
  letI : DecidableEq V := hDV
  have hClose (a : E) (ha : a∈T) : a∉D.P := by
    obtain ⟨g,hg,haQ⟩ := Finset.mem_biUnion.mp (hT ha)
    intro hp
    let c := Classical.choice (inferInstance : Nonempty C)
    have hh := (hQ g (hJG hg) a haQ).2 c
    unfold finiteContractRank at hh
    rw [Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hp),Nat.sub_self] at hh
    contradiction
  have hη : (∑ g∈J,Δ g)≤D.D := by
    rw [hSumD]
    exact Finset.sum_le_sum_of_subset_of_nonneg hJG (fun g hg _ => hδg g hg)
  have hP' : (D.P.card:ℝ)≤2*10^9*Y/k^2 := by simpa only [Y,X,k,mul_assoc] using hP
  have hD' : D.D≤1500*Y/k := by simpa only [Y,X,k,mul_assoc] using hD
  have hB' : D.cheap≤6000*Y/k := by simpa only [Y,X,k,mul_assoc] using hB
  have hkp : k*(D.P.card:ℝ)≤Y := by
    have hh := (le_div_iff₀ (sq_pos_of_pos hk0)).mp hP'
    have hle : 2*10^9*Y≤k*Y := mul_le_mul_of_nonneg_right
      (show (2:ℝ)*10^9≤k from (by norm_num : (2:ℝ)*10^9≤10^10).trans hk) hY
    apply le_of_mul_le_mul_right _ hk0
    calc
      _ = (D.P.card:ℝ)*k^2 := by ring
      _ ≤ _ := hh.trans (hle.trans_eq (mul_comm _ _))
  have hkD : k*D.D≤1500*Y := by
    rw [mul_comm]
    exact (le_div_iff₀ hk0).mp hD'
  have hBY : D.cheap≤Y := by
    have hh := (le_div_iff₀ hk0).mp hB'
    apply le_of_mul_le_mul_right _ hk0
    exact hh.trans ((mul_le_mul_of_nonneg_right (show (6000:ℝ)≤k from
      (by norm_num : (6000:ℝ)≤10^10).trans hk) hY).trans_eq (mul_comm k Y))
  have hDpos : 0≤D.D := D.D_nonneg
  have hFirst : rankLoad x (Finset.univ\J.biUnion Q)≤k*(D.P.card:ℝ)+D.cheap+
      2*k*(2*(d:ℝ)-1)*D.D := by
    dsimp only at hDrop
    change rankLoad x (Finset.univ\J.biUnion Q)≤_ at hDrop
    rw [hSumD,hSumB]
    exact hDrop
  have hDel : rankLoad x (Finset.univ\T)≤10000*k*Y := by
    have hYk : Y≤k*Y := by
      have hh : (1:ℝ)≤k := (by norm_num : (1:ℝ)≤10^10).trans hk
      simpa using mul_le_mul_of_nonneg_right hh hY
    have hdd : 2*(d:ℝ)-1≤2*k := by dsimp [k]; linarith
    have hquad : 2*k*(2*(d:ℝ)-1)*D.D≤(4*k)*(k*D.D) := by
      have hh := mul_le_mul_of_nonneg_left hdd (show 0≤2*k*D.D by positivity)
      nlinarith only [hh]
    have hquad' := hquad.trans (mul_le_mul_of_nonneg_left hkD (show 0≤4*k by positivity))
    have hErr := mul_le_mul_of_nonneg_left hη (show 0≤(d:ℝ)+1 by positivity)
    change k*(∑ g∈J,Δ g)≤k*D.D at hErr
    change rankLoad x (Finset.univ\T)≤rankLoad x (Finset.univ\J.biUnion Q)+
      k*(∑ g∈J,Δ g)+rankLoad (fun e => x e-z e) Finset.univ at hDrop'
    have hBig : (4*k)*(1500*Y) = 6000*(k*Y) := by ring
    have hLoss' : rankLoad (fun e => x e-z e) Finset.univ≤k*(D.P.card:ℝ) := hLoss
    linarith only [hDrop',hFirst,hErr,hLoss',hkp,hquad',hBig,hkD,hBY,hYk,hY]
  have hFinalErr : (∑ l : Finset V,
      |rankLoad x (T.filter (fun e => ed e=l))-
        (if l∈J.biUnion (fun g => (Q g).image ed) then 1/(d:ℝ) else 0)|)≤10000*Y := by
    have hCoef : (3*(d:ℝ)+2)≤3*k := by dsimp [k]; linarith
    have hA := mul_le_mul_of_nonneg_left hη (show 0≤3*(d:ℝ)+2 by positivity)
    have hB := mul_le_mul_of_nonneg_right hCoef hDpos
    have hC := mul_le_mul_of_nonneg_left hkD (show (0:ℝ)≤3 by norm_num)
    have hC' : (3*k)*D.D≤4500*Y := calc
      _ = 3*(k*D.D) := by ring
      _ ≤ 3*(1500*Y) := hC
      _ = _ := by ring
    have hLoss' : rankLoad (fun e => x e-z e) Finset.univ≤k*(D.P.card:ℝ) := hLoss
    linarith only [hErr,hA,hB,hC',hLoss',hkp,hY]
  refine ⟨D.P,T,J,Q,V,inferInstance,inferInstance,ed,col,slot,?_,hT,?_,?_,?_,?_,hUsed,
    hLine,hInt,hPt,hPairs,hSlots,hRank⟩
  · exact fun c => independent_rank_subsets (M.r c) (M.hr.cardLe c) (M.hr.step c)
      (S o) D.P D.sub (hS o c)
  · exact Finset.disjoint_left.mpr (fun a hp ht => hClose a ht hp)
  · simpa [Y,X,k,mul_assoc] using hP
  · simpa [Y,X,k,mul_assoc] using hDel
  · simpa [Y,X,mul_assoc] using hFinalErr

#print axioms sparse_exact_quantitative_stability_from_attained_law
end
end MatroidBounds
