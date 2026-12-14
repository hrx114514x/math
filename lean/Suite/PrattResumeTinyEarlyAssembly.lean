import Suite.PrattResumeFKLActualEarly
import Suite.PrattResumeTinyFirstFrontier

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000

private theorem pratt_exact_tiny_weight_mul (τ : ℝ) (q : ℕ) (w v : List ℕ)
    (hp : 0<readPrimePath q w) :
    prattTinyWeight τ q (w++v) =
      prattTinyWeight τ q w*prattTinyWeight τ (readPrimePath q w) v := by
  unfold prattTinyWeight
  rw [readPrimePath_append,List.length_append,pow_add]
  have H : (readPrimePath q w:ℝ)≠0 := by exact_mod_cast hp.ne'
  by_cases Hr : (readPrimePath (readPrimePath q w) v:ℝ)=0
  · simp [Hr]
  · field_simp [H,Hr]
    ring

/-- Exact early A(q) proof conditional on the cited external FKL count
    and true first-pre/short-tail windows.  The pre/tail split is
    by actual concatenation; no multiplicity of endpoints is suppressed. -/
theorem pratt_tiny_early_mass_from_FKL (η C b : ℝ) (hη : 0<η) (hη' : η≤1)
    (hb : 0≤b) (hC : 0≤C) (hSmall : 2*η*(b+5)≤1/16)
    (H : PrattFKLCount η C) :
    ∃ u₀ : ℝ, ∀ q : ℕ, q.Prime → 2<q → u₀≤Real.log (q:ℝ) →
      ∀ (Before After : Finset (List ℕ)) (pre tail : List ℕ→List ℕ),
      (∀ w∈Before,(∀ m∈w,2≤m) ∧
        (∀ n ≤ w.length,(readPrimePath q (w.take n)).Prime) ∧
        (readPrimePath q w:ℝ)/(q:ℝ)≤(Real.log (q:ℝ))^(b+5)) →
      (∀ w∈After,pre w++tail w=w) →
      (∀ u∈After.image pre,(∀ m∈u,2≤m) ∧
        (∀ n ≤ u.length,(readPrimePath q (u.take n)).Prime) ∧
        (readPrimePath q u:ℝ)/(q:ℝ)≤(Real.log (q:ℝ))^(b+5)) →
      (∀ u∈After.image pre,
        ∑ v∈((After.filter fun w=>pre w=u).image tail),
          prattTinyWeight ((2:ℝ)^η) (readPrimePath q u) v≤(Real.log (q:ℝ))^(1/16:ℝ)) →
      (∑ w∈Before,prattTinyWeight ((2:ℝ)^η) q w) +
        (∑ w∈After,prattTinyWeight ((2:ℝ)^η) q w) ≤ (Real.log (q:ℝ))^(1/4:ℝ) := by
  classical
  obtain ⟨C₁,hC₁,HC⟩:=pratt_fkl_early_prefix_weight η C b hη hη' hb hC hSmall H
  have HG := (tendsto_rpow_atTop (show (0:ℝ)<1/8 by norm_num)).eventually_ge_atTop (2*C₁)
  obtain ⟨u₀,hu₀⟩:=Filter.eventually_atTop.mp HG
  refine ⟨max 1 u₀,fun q hq hq₂ hU Before After pre tail hBefore hSplit hPrefix hAfter=>?_⟩
  let u := Real.log (q:ℝ)
  let τ := (2:ℝ)^η
  let W := After.image pre
  have hU₁ : 1≤u := (le_max_left _ _).trans hU
  have HA₀ := HC q hq hq₂ hU₁ Before hBefore
  have HA₁ := HC q hq hq₂ hU₁ W hPrefix
  let hV (p : List ℕ) := ∑ v∈((After.filter fun w=>pre w=p).image tail),
    prattTinyWeight τ (readPrimePath q p) v
  have HAfter : ∑ w∈After,prattTinyWeight τ q w =
      ∑ p∈W,prattTinyWeight τ q p*hV p := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (show ∀ w∈After,pre w∈W from fun w hw=>Finset.mem_image_of_mem _ hw)]
    apply Finset.sum_congr rfl
    intro p hp
    let F := After.filter (fun w=>pre w=p)
    have hInj : ∀ x∈F,∀ y∈F,tail x=tail y→x=y := by
      intro x hx y hy E
      obtain ⟨hxA,hxp⟩:=Finset.mem_filter.mp hx
      obtain ⟨hyA,hyp⟩:=Finset.mem_filter.mp hy
      calc
        x = p++tail x := by rw [←hxp,hSplit x hxA]
        _ = p++tail y := by rw [E]
        _ = y := by rw [←hyp,hSplit y hyA]
    have hpQ : 0<readPrimePath q p := by
      have H := (hPrefix p hp).2.1 p.length le_rfl
      rw [List.take_length] at H
      exact H.pos
    change (∑ w∈F,prattTinyWeight τ q w)=prattTinyWeight τ q p*(∑ v∈F.image tail,prattTinyWeight τ (readPrimePath q p) v)
    rw [Finset.sum_image hInj,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    obtain ⟨hwA,hwp⟩:=Finset.mem_filter.mp hw
    have HW : p++tail w=w := by rw [←hwp,hSplit w hwA]
    conv_lhs => rw [←HW]
    exact pratt_exact_tiny_weight_mul τ q p (tail w) hpQ
  rw [HAfter]
  exact pratt_first_frontier_early_mass W u C₁ (∑ w∈Before,prattTinyWeight τ q w)
    (prattTinyWeight τ q) hV hU₁ (fun _ _=>by unfold prattTinyWeight; positivity)
    hAfter HA₁ HA₀ hC₁ (hu₀ u ((le_max_right _ _).trans hU))

#print axioms pratt_tiny_early_mass_from_FKL
end
end Pratt
