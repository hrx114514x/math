import Suite.MatroidV22RainbowPriceReversal

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B Ω : Type} [Fintype E] [Fintype C] [Fintype B] [Fintype Ω]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

theorem sparse_rainbow_ordinary_slack_le_actual
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (S : Finset E) (hS : commonRankIndependent r S)
    (x : E→ℝ) (hx : x∈commonRankSet r) :
    sparseOrdinarySlack part (sparseActualOrdinary part loc) S x≤
      sparseRainbowClosureSlack r S x := by
  classical
  have hEq := sparse_literal_residual_closure_slack r hr part loc hR h0 hm S hS x
  change sparseLiteralSlack part loc x S=sparseRainbowClosureSlack r S x-
    sparseOrdinarySlack part (sparseActualOrdinary part loc) S x at hEq
  have hPos : 0≤sparseLiteralSlack part loc x S := by
    unfold sparseLiteralSlack
    apply Finset.sum_nonneg
    intro p _
    let I := S.filter (fun e => part p.1 e=p.2)
    let T := actualRankClosure (loc p) I∩Finset.univ.filter (fun e => part p.1 e=p.2)
    have hT (a : E) (ha : a∈T) : part p.1 a=p.2 :=
      (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
    have hr : r p.1 T≤loc p I := calc
      _ = loc p T := direct_sum_same_part_rank (part p.1) (fun b => loc (p.1,b))
        (r p.1) (hR p.1) (fun b => h0 _) T p.2 hT
      _ ≤ loc p (actualRankClosure (loc p) I) := hm p Finset.inter_subset_left
      _ = _ := actualRankClosure_rank (loc p) (hm p) (hs p) I
    exact sub_nonneg.mpr ((hx.2 p.1 T).trans (by exact_mod_cast hr))
  linarith only [hEq,hPos]

/-- Equation (3) of the rainbow manuscript with exact constants:
normalized expected anchor deficit ≤2 times closure slack plus
4 times outside multiple-block mass. -/
theorem sparse_rainbow_expected_actual_deficit
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (x q : E→ℝ) (hx : x∈commonRankSet r)
    (S : Ω→Finset E) (hS : ∀ o,commonRankIndependent r (S o))
    (hOpt : ∀ o T,commonRankIndependent r T → rankLoad q T≤rankLoad q (S o))
    (w : Ω→E→ℝ) (hw : ∀ o e,0≤w o e ∧ w o e≤x e)
    (hClip : ∀ o,rankLoad x Finset.univ-rankLoad (w o) Finset.univ≤sparseRainbowClosureSlack r (S o) x)
    (τ : ℝ) (hτ : 0<τ) (μ : Ω→ℝ) (hμ : ∀ o,0≤μ o)
    (hMarg : ∀ e,(∑ o∈Finset.univ.filter (fun o => e∈S o),μ o)=x e/τ) :
    let ord := sparseActualOrdinary part loc
    sparseBrackets τ μ (fun o => sparseRainbowAnchorDeficit r part ord (S o) x (w o) q)≤
      2*sparseBrackets τ μ (fun o => sparseRainbowClosureSlack r (S o) x)+
      4*sparseBrackets τ μ (fun o => sparseRainbowExtraBlockMass r (S o) x) := by
  classical
  dsimp only
  let ord := sparseActualOrdinary part loc
  let D (o : Ω) := sparseRainbowAnchorDeficit r part ord (S o) x (w o) q
  let s (o : Ω) := sparseRainbowClosureSlack r (S o) x
  let m (o : Ω) := sparseRainbowExtraBlockMass r (S o) x
  let cheap := sparsePricePressure part ord x (fun f a => q a<q f)
  let exp := sparsePricePressure part ord x (fun f a => q f<q a)
  let ch (o : Ω) := rankLoad cheap (S o)
  let ex (o : Ω) := rankLoad exp (S o)
  let br := sparseBrackets τ μ
  have hDet (o : Ω) : D o≤2*s o+2*m o+ch o := by
    have h := sparse_rainbow_actual_anchor_deficit r hr part loc hR h0 hm (S o) (hS o) x (w o) q
      hx (hw o) (hOpt o)
    have h' := sparse_rainbow_ordinary_slack_le_actual r hr part loc hR h0 hm hs (S o) (hS o) x hx
    have h'' := hClip o
    change D o≤sparseOrdinarySlack part ord (S o) x+2*m o+ch o+
      (rankLoad x Finset.univ-rankLoad (w o) Finset.univ) at h
    change sparseOrdinarySlack part ord (S o) x≤s o at h'
    change rankLoad x Finset.univ-rankLoad (w o) Finset.univ≤s o at h''
    linarith only [h,h',h'']
  have hPrice : br ch=br ex := by
    have h1 := sparse_normalized_selector_score τ hτ.ne' x cheap μ S hMarg Finset.univ
    have h2 := sparse_normalized_selector_score τ hτ.ne' x exp μ S hMarg Finset.univ
    simp only [Finset.inter_univ] at h1 h2
    exact h1.trans ((sparse_rainbow_price_pressure_swap part ord x q).trans h2.symm)
  have hE : br ex≤2*br m := by
    have h := sparseBrackets_mono τ hτ.le μ hμ ex (fun o => 2*m o)
      (fun o => sparse_rainbow_ordinary_expensive_only_multiblocked r hr part loc hR h0 hm
        (S o) (hS o) x q hx.1 (hOpt o))
    simpa only [sparseBrackets_mul] using h
  have h := sparseBrackets_mono τ hτ.le μ hμ D (fun o => 2*s o+2*m o+ch o) hDet
  simp only [sparseBrackets_add,sparseBrackets_mul] at h
  change br D≤2*br s+2*br m+br ch at h
  rw [hPrice] at h
  change br D≤2*br s+4*br m
  linarith only [h,hE]

#print axioms sparse_rainbow_ordinary_slack_le_actual
#print axioms sparse_rainbow_expected_actual_deficit
end
end MatroidBounds
