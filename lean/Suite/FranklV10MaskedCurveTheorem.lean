import Suite.FranklV10MaskedCurveExtrema
import Suite.FranklV10MaskedCurveProduct
import Suite.FranklV10MaskedRegularStrict

namespace FranklV10MaskedCurveTheorem
open Set Real FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedWorld
open FranklV10MaskedCurveOptimizer FranklV10MaskedCurveExtrema FranklV10MaskedCurveProduct
open FranklV10MaskedKLCoeff FranklV10MaskedRegularCurve FranklV10MaskedRegularStrict
noncomputable section

def entropyCurve {n : ℕ} (G : Finset (Binary n)) (s : ℝ) :=
  sSup (curveObjective '' curveDomain G s)

def deficitCurve {n : ℕ} (G : Finset (Binary n)) (s : ℝ) :=
  (n:ℝ)*bitEntropy s-entropyCurve G s

theorem entropyCurve_has_max {n : ℕ} (G : Finset (Binary n)) (s : ℝ)
    (hE : emptyWord n∈G) (hF : fullWord n∈G) (hs : 0≤s) (hs' : s≤1) :
    ∃ p∈curveDomain G s,(curveObjective p=entropyCurve G s) ∧
      IsMaxOn curveObjective (curveDomain G s) p := by
  obtain ⟨p,hp,hmax⟩ := entropy_curve_max_exists G s (curveDomain_nonempty G hE hF hs hs')
  have hh : IsGreatest (curveObjective '' curveDomain G s) (curveObjective p) := by
    refine ⟨⟨p,hp,rfl⟩,?_⟩
    intro y hy
    obtain ⟨q,hq,rfl⟩ := hy
    exact hmax hq
  exact ⟨p,hp,hh.csSup_eq.symm,hmax⟩

/-- Exact entropy-curve inequality (12), including the asserted
strictness. Maximum-entropy laws exist on the actual finite
intersection-closed family and the intersection law is feasible. -/
theorem multiplicative_entropy_curve {n : ℕ} (G : Finset (Binary n)) (hG : InterClosed G)
    (hE : emptyWord n∈G) (hF : fullWord n∈G)
    {s t : ℝ} (hs : 0<s) (hs' : s<1) (ht : 0<t) (ht' : t<1) :
    (deficitCurve G (s*t)≤KLk s t*deficitCurve G s+s*deficitCurve G t) ∧
      (0<deficitCurve G s → deficitCurve G (s*t)<KLk s t*deficitCurve G s+s*deficitCurve G t) := by
  obtain ⟨p,hp,hpF,_⟩ := entropyCurve_has_max G s hE hF hs.le hs'.le
  obtain ⟨q,hq,hqF,_⟩ := entropyCurve_has_max G t hE hF ht.le ht'.le
  obtain ⟨r,_,hrF,hrmax⟩ := entropyCurve_has_max G (s*t) hE hF (mul_nonneg hs.le ht.le)
    (mul_le_one₀ hs'.le ht.le ht'.le)
  obtain ⟨X,hXS,hXM,hXB,hXs⟩ := normalized_law_curveWords hp
  obtain ⟨Y,hYS,hYM,hYB,hYt⟩ := normalized_law_curveWords hq
  have hX : X.support=Finset.univ ∧ X.mass=p ∧ X.bit=binaryBit := ⟨hXS,hXM,hXB⟩
  have hY : Y.support=Finset.univ ∧ Y.mass=q ∧ Y.bit=binaryBit := ⟨hYS,hYM,hYB⟩
  have hXY : outEntropy X Y n≤entropyCurve G (s*t) := by
    have hh := hrmax (inter_law_feasible hG hp hq)
    change curveObjective (interLaw p q)≤curveObjective r at hh
    rw [interLaw_objective p q X Y hX hY,hrF] at hh
    exact hh
  have hXp : prefixEntropy X.support X.mass X.bit n=entropyCurve G s := by
    rw [hX.1,hX.2.1,hX.2.2]
    exact hpF
  have hYp : prefixEntropy Y.support Y.mass Y.bit n=entropyCurve G t := by
    rw [hY.1,hY.2.1,hY.2.2]
    exact hqF
  have h₁ : deficitCurve G (s*t)≤(n:ℝ)*bitEntropy (s*t)-outEntropy X Y n :=
    sub_le_sub_left hXY _
  constructor
  · apply h₁.trans
    unfold deficitCurve
    simpa only [hXp,hYp] using regular_product_deficit X Y n hs hs' ht ht' hXs hYt
  · intro hδ
    apply lt_of_le_of_lt h₁
    have hxδ : 0<(n:ℝ)*bitEntropy s-prefixEntropy X.support X.mass X.bit n := by
      rw [hXp]
      exact hδ
    unfold deficitCurve
    simpa only [hXp,hYp] using regular_product_deficit_strict X Y n hs hs' ht ht' hXs hYt hxδ

end
end FranklV10MaskedCurveTheorem
#print axioms FranklV10MaskedCurveTheorem.multiplicative_entropy_curve
