import Suite.PrattResumeTrieDecorations

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

theorem pratt_plane_finite_shapes_count (S : Finset PlaneForest) (j : ℕ)
    (hS : ∀ f∈S,f.nodes=j) : S.card≤4^j := by
  classical
  let F (f : {f : PlaneForest // f∈S}) (i : Fin (2*j)) : Bool :=
    f.val.contour[i.val]'(by rw [PlaneForest.contour_length,hS _ f.prop]; exact i.isLt)
  have hF : Function.Injective F := by
    intro a b E
    apply Subtype.ext
    apply PlaneForest.contour_injective
    have ha : a.val.contour.length=2*j := by rw [PlaneForest.contour_length,hS _ a.prop]
    have hb : b.val.contour.length=2*j := by rw [PlaneForest.contour_length,hS _ b.prop]
    apply List.ext_getElem (ha.trans hb.symm)
    intro i hi _
    exact congrFun E ⟨i,ha ▸ hi⟩
  have H := Fintype.card_le_of_injective F hF
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,pow_mul] at H
  simpa using H

/-- Summation over every realized finite collection of actual local
    decorations gives the sharp manuscript factor 4^j for plane shapes
    and the exact geometric harmonic run bound. -/
theorem pratt_actual_fixed_size_forest_sum (Y : ℕ) (F τ : ℝ)
    (hF : 1≤F) (hτ : 0≤τ) (hτ₂ : τ≤2)
    (hY : 3904*Real.log 2≤Real.log (Y:ℝ)) (hYp : 0<Y)
    (I : Finset ℕ) (N j k q : ℕ) (hI : ∀ i∈I,i ≤ N)
    (T : Finset PrattLabelledForest) (hq : q.Coprime (prattCutoffModulus Y))
    (hShape : ∀ d∈T,d.shape.nodes=j ∧ d.shape.leaves=k)
    (hDec : ∀ d∈T,
      let P := prattCutoffModulus Y
      let B (i : ℕ) := if prattScale i≤F*Real.log (Y:ℝ) then prattMultiplierIndex i else ∅
      d∈prattDecoratedShape (I.biUnion B) (fun p=>p.Coprime P) (fun m a=>(m*a+1)%P)
        d.shape (q%P)) :
    ∑ d∈T,prattForestWeight (fun m=>τ/(m:ℝ)) d ≤
      (4:ℝ)^j*(prattTVConstant F)^j*((prattScale N/prattScale 0)^(1/4:ℝ))^(2*k) := by
  classical
  let w (m : ℕ) := τ/(m:ℝ)
  have hW0 (d : PrattLabelledForest) : 0≤prattForestWeight w d := by
    induction d with
    | empty => simp [prattForestWeight]
    | branch m a b ha hb => exact mul_nonneg (mul_nonneg (div_nonneg hτ (by positivity)) ha) hb
  let S := T.image PrattLabelledForest.shape
  have hS (f : PlaneForest) (hf : f∈S) : f.nodes=j ∧ f.leaves=k := by
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hf
    exact hShape d hd
  let H := (prattTVConstant F)^j*((prattScale N/prattScale 0)^(1/4:ℝ))^(2*k)
  have hH : 0≤H := by
    have hc := (pratt_local_path_rates_explicit Y F τ hY hYp hF hτ hτ₂).1
    have hc' : 0≤prattTVConstant F := by
      unfold prattTVConstant
      exact mul_nonneg hc.le (div_nonneg (by norm_num) (sub_nonneg.mpr prattDescentBase_lt_one.le))
    have HS : 0≤prattScale N/prattScale 0 := div_nonneg (prattScale_pos _).le (prattScale_pos _).le
    unfold H
    positivity
  have Hbound (f : PlaneForest) (hf : f∈S) :
      ∑ d∈T.filter (fun d=>d.shape=f),prattForestWeight w d ≤ H := by
    let P := prattCutoffModulus Y
    let B (i : ℕ) := if prattScale i≤F*Real.log (Y:ℝ) then prattMultiplierIndex i else ∅
    have HH := pratt_actual_decorated_shape_weights Y F τ hF hτ hτ₂ hY hYp I N hI f q hq
    rw [(hS f hf).1,(hS f hf).2] at HH
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _=>hW0 d)).trans HH
    intro d hd
    have hD := Finset.mem_filter.mp hd
    have H := hDec d hD.1
    rwa [hD.2] at H
  change (∑ d∈T,prattForestWeight w d) ≤ (4:ℝ)^j*(prattTVConstant F)^j*((prattScale N/prattScale 0)^(1/4:ℝ))^(2*k)
  rw [←Finset.sum_fiberwise_of_maps_to
    (show ∀ d∈T,d.shape∈S from fun d hd=>Finset.mem_image_of_mem _ hd)]
  calc
    _ ≤ ∑ _f∈S,H := Finset.sum_le_sum Hbound
    _ = (S.card:ℝ)*H := by simp
    _ ≤ (4:ℝ)^j*H := by
      have HC : (S.card:ℝ)≤(4:ℝ)^j := by
        exact_mod_cast (pratt_plane_finite_shapes_count S j (fun f hf=>(hS f hf).1))
      exact mul_le_mul_of_nonneg_right HC hH
    _ = _ := by unfold H; ring

#print axioms pratt_actual_fixed_size_forest_sum
end
end Pratt
