import Suite.MatroidV22RainbowExtremeNotSmall
import Suite.MatroidV22RainbowClosureBudget
import Suite.MatroidV10SlotCapacity

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C Ω : Type} [Fintype E] [Fintype C] [Fintype Ω]
  [DecidableEq E] [Nonempty E]

/-- The final rainbow obstruction criterion: once every outside element
has an original parallel selected neighbor in every realization, a
positive extreme critical law cannot have τ>k−1. -/
theorem sparse_rainbow_original_parallel_cover_obstruction
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r) (hC : 2≤Fintype.card C)
    (x : E→ℝ) (hx : x∈(commonRankSet r).extremePoints ℝ) (hpos : ∀ e,0<x e)
    (S : Ω→Finset E) (μ : Ω→ℝ) (hμ : ∀ o,0≤μ o) (hμ1 : ∑ o : Ω, μ o=1)
    (τ : ℝ) (hτ : 0<τ)
    (hMarg : ∀ e,(∑ o∈Finset.univ.filter (fun o => e∈S o),μ o)=x e/τ)
    (hCover : ∀ o e,e∉S o → ∃ c,∃ f∈S o,r c {e,f}≤1) :
    τ≤(Fintype.card C:ℝ)-1 := by
  classical
  apply le_of_not_gt
  intro hgt
  let k := (Fintype.card C:ℝ)
  have hk : 0<k-1 := by
    have hh : (2:ℝ)≤Fintype.card C := by exact_mod_cast hC
    dsimp [k]
    linarith
  have hFor (a : E) : x a<1/(k-1) := by
    let F (c : C) := (Finset.univ : Finset E).filter (fun b => r c {a,b}≤1)
    have hCap (c : C) : rankLoad x (F c)≤1 := by
      apply sparse_rank_load_retained_class r hr c ∅ x
      · intro c' T _
        simpa only [finiteContractRank,Finset.union_empty,hr.zero,Nat.sub_zero] using hx.1.2 c' T
      · simpa [finiteContractRank,hr.zero] using hr.singleton c a
      · intro b hb
        exact ⟨by simpa [finiteContractRank,hr.zero] using hr.singleton c b,
          by simpa [finiteContractRank,hr.zero] using (Finset.mem_filter.mp hb).2⟩
    let v (o : Ω) : ℝ := if a∈S o then 1 else 0
    let count (c : C) (o : Ω) : ℝ := ((S o∩F c).card:ℝ)
    let br := sparseBrackets τ μ
    have hPoint (o : Ω) : 1+(k-1)*v o≤∑ c : C,count c o := by
      by_cases h : a∈S o
      · have h1 (c : C) : 1≤count c o := by
          have ha : a∈F c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [hr.singleton]⟩
          have hp := Finset.card_pos.mpr ⟨a,Finset.mem_inter.mpr ⟨h,ha⟩⟩
          change (1:ℝ)≤((S o∩F c).card:ℝ); exact_mod_cast (show 1≤(S o∩F c).card from hp)
        have hh := Finset.sum_le_sum (s := (Finset.univ : Finset C)) (fun c _ => h1 c)
        simpa [v,h,k] using hh
      · obtain ⟨c,b,hb,hb'⟩ := hCover o a h
        have hp : 1≤count c o := by
          have hF' : b∈F c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb'⟩
          have h : 0<(S o∩F c).card := Finset.card_pos.mpr ⟨b,Finset.mem_inter.mpr ⟨hb,hF'⟩⟩
          change (1:ℝ)≤((S o∩F c).card:ℝ)
          exact_mod_cast (show 1≤(S o∩F c).card from h)
        have hh := Finset.single_le_sum (s := (Finset.univ : Finset C)) (f := fun c => count c o)
          (fun c _ => by dsimp [count]; positivity) (Finset.mem_univ c)
        simpa [v,h] using hp.trans hh
    have hV : br v=x a := by
      have he (o : Ω) : rankLoad (fun _ => (1:ℝ)) (S o∩{a})=v o := by
        have hr : S o∩{a}=if a∈S o then {a} else ∅ := by
          by_cases h : a∈S o <;> ext e <;> simp [h,Finset.mem_inter] <;> grind
        rw [hr]
        by_cases h : a∈S o <;> simp [v,h,rankLoad]
      have h := sparse_normalized_selector_score τ hτ.ne' x (fun _ => 1) μ S hMarg {a}
      simpa only [he,Finset.sum_singleton,mul_one] using h
    have hCount (c : C) : br (count c)=rankLoad x (F c) := by
      have h := sparse_normalized_selector_score τ hτ.ne' x (fun _ => 1) μ S hMarg (F c)
      simpa [rankLoad,Finset.sum_const,count] using h
    have hSum : br (fun o => ∑ c : C,count c o)=∑ c : C,br (count c) := by
      unfold br sparseBrackets
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    have hNorm := sparseBrackets_mono τ hτ.le μ hμ (fun o => 1+(k-1)*v o)
      (fun o => ∑ c : C,count c o) hPoint
    rw [sparseBrackets_add,sparseBrackets_const τ 1 μ hμ1,sparseBrackets_mul,mul_one] at hNorm
    change τ+(k-1)*br v≤br (fun o => ∑ c : C,count c o) at hNorm
    rw [hV,hSum] at hNorm
    simp_rw [hCount] at hNorm
    have hK : (∑ c : C,rankLoad x (F c))≤k := by
      simpa [k] using Finset.sum_le_sum (s := (Finset.univ : Finset C)) (fun c _ => hCap c)
    apply (lt_div_iff₀ hk).mpr
    have ht : k-1<τ := hgt
    have h := hNorm.trans hK
    nlinarith only [h,ht]
  exact sparse_rainbow_extreme_not_all_small r hr hC x hx hpos hFor

#print axioms sparse_rainbow_original_parallel_cover_obstruction
end
end MatroidBounds
