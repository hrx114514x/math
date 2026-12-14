import Suite.PrattResumeLabelDepthStickSimplexActualProduct
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Classical
noncomputable section

def prattFlatStick : (n : ℕ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0,_,_ => fun i => Fin.elim0 i
  | n+1,r,u => Fin.cons (r*u 0) (prattFlatStick n (r*(1-u 0)) (fun i => u i.succ))

def prattSimplexBefore (n : ℕ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), v j

def prattRealSimplexRaw (n : ℕ) (r : ℝ) (v : Fin n → ℝ) : ℝ :=
  if (∀ i,0 < v i) ∧ (∑ i,v i) < r then
    ∏ i,(r-prattSimplexBefore n v i)⁻¹
  else 0

def prattLabelRealSimplexDensity (n : ℕ) (v : Fin n → ℝ) : ℝ :=
  prattRealSimplexRaw n 1 v

theorem pratt_flat_stick_cons (n : ℕ) (r u : ℝ) (v : Fin n → ℝ) :
    prattFlatStick (n+1) r (Fin.cons u v) =
      Fin.cons (r*u) (prattFlatStick n (r-r*u) v) := by
  rw [show r-r*u = r*(1-u) by ring]
  simp [prattFlatStick]

theorem pratt_flat_stick_uncurry_continuous (n : ℕ) :
    Continuous (fun p : ℝ × (Fin n → ℝ) => prattFlatStick n p.1 p.2) := by
  induction n with
  | zero =>
    apply continuous_pi
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    apply continuous_pi
    intro i
    refine Fin.cases (motive:=fun i => Continuous (fun p : ℝ × (Fin (n+1) → ℝ) => prattFlatStick (n+1) p.1 p.2 i)) ?_ (fun j => ?_) i
    · have h0 : Continuous (fun p : ℝ × (Fin (n+1) → ℝ) => p.1*p.2 0) := by fun_prop
      simpa [prattFlatStick] using h0
    · have h : Continuous (fun p : ℝ × (Fin (n+1) → ℝ) =>
          (p.1*(1-p.2 0),fun j : Fin n => p.2 j.succ)) := by fun_prop
      simpa [prattFlatStick] using (continuous_apply j).comp (ih.comp h)

private theorem pratt_before_cons_zero (n : ℕ) (x : ℝ) (v : Fin n → ℝ) :
    prattSimplexBefore (n+1) (Fin.cons x v) 0 = 0 := by
  simp [prattSimplexBefore]

private theorem pratt_before_cons_succ (n : ℕ) (x : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    prattSimplexBefore (n+1) (Fin.cons x v) i.succ = x + prattSimplexBefore n v i := by
  simp only [prattSimplexBefore,Finset.sum_filter]
  rw [Fin.sum_univ_succ]
  simp

theorem pratt_real_simplex_raw_cons (n : ℕ) (r x : ℝ) (v : Fin n → ℝ) :
    prattRealSimplexRaw (n+1) r (Fin.cons x v) =
      if x ∈ Ioo 0 r then r⁻¹*prattRealSimplexRaw n (r-x) v else 0 := by
  have S : (∑ i,(@Fin.cons n (fun _ => ℝ) x v) i) = x + ∑ i,v i := by
    rw [Fin.sum_univ_succ]; simp
  have P : (∀ i : Fin (n+1), (0:ℝ) < (@Fin.cons n (fun _ => ℝ) x v) i) ↔ 0<x ∧ (∀ i,0<v i) := by
    constructor
    · intro h
      exact ⟨by simpa using h 0,fun i => by simpa using h i.succ⟩
    · rintro ⟨h0,hv⟩ i
      exact Fin.cases (motive:=fun i => (0:ℝ) < (@Fin.cons n (fun _ => ℝ) x v) i) (by simpa using h0) (fun j => by simpa using hv j) i
  have A : (∏ i,(r-prattSimplexBefore (n+1) (Fin.cons x v) i)⁻¹) =
      r⁻¹*(∏ i,((r-x)-prattSimplexBefore n v i)⁻¹) := by
    rw [Fin.prod_univ_succ,pratt_before_cons_zero,sub_zero]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [pratt_before_cons_succ]; congr 1; ring
  unfold prattRealSimplexRaw
  simp only [P,S,A]
  by_cases C : (∀ i,0<v i) ∧ (∑ i,v i)<r-x
  · have sv : 0 ≤ ∑ i,v i := Finset.sum_nonneg fun i _ => (C.1 i).le
    by_cases H : x∈Ioo 0 r
    · rw [if_pos H,if_pos C,if_pos ⟨⟨H.1,C.1⟩,by linarith [C.2]⟩]
    · rw [if_neg H,if_neg]
      rintro ⟨⟨hx,_⟩,hs⟩
      exact H ⟨hx,by linarith⟩
  · have NC : ¬ ((0 < x ∧ ∀ i,0 < v i) ∧ x + ∑ i,v i < r) := by
      rintro ⟨⟨_,hv⟩,hs⟩
      exact C ⟨hv,by linarith⟩
    rw [if_neg NC,if_neg C,mul_zero]
    split <;> rfl

theorem pratt_real_simplex_raw_measurable (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => prattRealSimplexRaw n p.1 p.2) := by
  have hc (i : Fin n) : Measurable (fun p : ℝ × (Fin n → ℝ) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hb (i : Fin n) : Measurable (fun p : ℝ × (Fin n → ℝ) => prattSimplexBefore n p.2 i) :=
    Finset.measurable_sum _ fun j _ => hc j
  apply Measurable.ite _ (Finset.measurable_prod _ fun i _ => (measurable_fst.sub (hb i)).inv) measurable_const
  have E : {p : ℝ × (Fin n → ℝ) | (∀ i, 0 < p.2 i) ∧ (∑ i,p.2 i) < p.1} =
      (⋂ i : Fin n, {p : ℝ × (Fin n → ℝ) | 0 < p.2 i}) ∩
        {p : ℝ × (Fin n → ℝ) | (∑ i,p.2 i) < p.1} := by ext p; simp
  rw [E]
  exact (MeasurableSet.iInter fun i : Fin n => measurableSet_lt measurable_const (hc i)).inter
    (measurableSet_lt (Finset.measurable_sum _ fun i _ => hc i) measurable_fst)

theorem pratt_real_simplex_raw_nonneg (n : ℕ) (r : ℝ) (v : Fin n → ℝ) :
    0 ≤ prattRealSimplexRaw n r v := by
  unfold prattRealSimplexRaw
  split_ifs with h
  · apply Finset.prod_nonneg
    intro i _
    apply inv_nonneg.mpr
    apply sub_nonneg.mpr
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ => (h.1 j).le)).trans h.2.le
  · exact le_rfl

end
end Pratt
#print axioms Pratt.pratt_real_simplex_raw_cons

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Classical
noncomputable section

private theorem pratt_dilate_unit_map (r : ℝ) (hr : 0<r) :
    prattUnitUniform.map (r*·) = ENNReal.ofReal r⁻¹ • (volume.restrict (Ioo (0:ℝ) r)) := by
  have e : (r*·) ⁻¹' Ioo 0 r = Ioo (0:ℝ) 1 := by
    ext u
    simp only [mem_preimage,mem_Ioo]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨pos_of_mul_pos_right h1 hr.le,(mul_lt_mul_left hr).mp (by simpa using h2)⟩
    · rintro ⟨h1,h2⟩
      exact ⟨mul_pos hr h1,by simpa using (mul_lt_mul_left hr).mpr h2⟩
  rw [prattUnitUniform,←e,←Measure.restrict_map (measurable_const_mul r) measurableSet_Ioo,
    Real.map_volume_mul_left hr.ne',abs_of_pos (inv_pos.mpr hr),Measure.restrict_smul]

private theorem pratt_dilate_lintegral (r : ℝ) (hr : 0<r) (hR : r≤1)
    (H : ℝ → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ u,H (r*u) ∂prattUnitUniform) =
      ∫⁻ x,(Ioo (0:ℝ) r).indicator (fun x => ENNReal.ofReal r⁻¹*H x) x ∂prattUnitUniform := by
  rw [←lintegral_map hH (measurable_const_mul r),pratt_dilate_unit_map r hr,lintegral_smul_measure,smul_eq_mul,
      ←lintegral_const_mul _ hH,lintegral_indicator measurableSet_Ioo,prattUnitUniform,
      Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr (Ioo_subset_Ioo_right hR)]

end
end Pratt

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

private theorem pratt_measurable_tuple_cons (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => (@Fin.cons n (fun _ => ℝ) p.1 p.2)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.cases (motive:=fun i => Measurable (fun p : ℝ × (Fin n → ℝ) => (@Fin.cons n (fun _ => ℝ) p.1 p.2) i))
    ?_ (fun j => ?_) i
  · simpa using (measurable_fst : Measurable (Prod.fst : ℝ × (Fin n → ℝ) → ℝ))
  · simpa using (measurable_pi_apply j).comp (measurable_snd :
      Measurable (Prod.snd : ℝ × (Fin n → ℝ) → (Fin n → ℝ)))

private theorem pratt_pi_cons_lintegral (n : ℕ) (F : (Fin (n+1) → ℝ) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ u,F u ∂(Measure.pi fun _ : Fin (n+1) => prattUnitUniform)) =
      ∫⁻ x, ∫⁻ v,F (Fin.cons x v) ∂(Measure.pi fun _ : Fin n => prattUnitUniform) ∂prattUnitUniform := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (0 : Fin (n+1))
  have hE := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => prattUnitUniform) (0 : Fin (n+1))).symm e
  have eqE (u : ℝ) (v : Fin n → ℝ) : e.symm (u,v) = Fin.cons u v := by
    simp [e,Fin.insertNth_zero',Fin.consEquiv]
  have h := hE.lintegral_comp hF
  have hM : Measurable (fun z : ℝ × (Fin n → ℝ) => F (e.symm z)) := hF.comp e.symm.measurable
  rw [←h,lintegral_prod _ hM.aemeasurable]
  simp_rw [eqE]

private theorem pratt_flat_stick_measurable (n : ℕ) (r : ℝ) :
    Measurable (prattFlatStick n r) :=
  (pratt_flat_stick_uncurry_continuous n).measurable.comp (measurable_const.prodMk measurable_id)

private theorem pratt_raw_measurable (n : ℕ) (r : ℝ) : Measurable (prattRealSimplexRaw n r) :=
  (pratt_real_simplex_raw_measurable n).comp (measurable_const.prodMk measurable_id)

theorem pratt_flat_stick_lintegral_density (n : ℕ) (r : ℝ) (hr : 0<r) (hR : r≤1)
    (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ u,F (prattFlatStick n r u) ∂(Measure.pi fun _ : Fin n => prattUnitUniform)) =
      ∫⁻ v,ENNReal.ofReal (prattRealSimplexRaw n r v)*F v
        ∂(Measure.pi fun _ : Fin n => prattUnitUniform) := by
  induction n generalizing r with
  | zero =>
    have e (u : Fin 0 → ℝ) : prattFlatStick 0 r u=u := funext fun i => Fin.elim0 i
    simp [e,prattRealSimplexRaw,Finset.univ_eq_empty,hr]
  | succ n ih =>
    have h1 : Measurable (fun u => F (prattFlatStick (n+1) r u)) :=
      hF.comp (pratt_flat_stick_measurable _ _)
    have h2 : Measurable (fun v => ENNReal.ofReal (prattRealSimplexRaw (n+1) r v)*F v) :=
      ((pratt_raw_measurable _ _).ennreal_ofReal).mul hF
    rw [pratt_pi_cons_lintegral n _ h1,pratt_pi_cons_lintegral n _ h2]
    simp_rw [pratt_flat_stick_cons]
    let H (x : ℝ) : ℝ≥0∞ :=
      ∫⁻ v, ENNReal.ofReal (prattRealSimplexRaw n (r-x) v)*F (Fin.cons x v)
        ∂(Measure.pi fun _ : Fin n => prattUnitUniform)
    have hProd : Measurable (fun p : ℝ × (Fin n → ℝ) =>
        ENNReal.ofReal (prattRealSimplexRaw n (r-p.1) p.2)*F ((@Fin.cons n (fun _ => ℝ) p.1 p.2))) :=
      (((pratt_real_simplex_raw_measurable n).comp
        ((measurable_const.sub measurable_fst).prodMk measurable_snd)).ennreal_ofReal).mul
          (hF.comp (pratt_measurable_tuple_cons n))
    have hH : Measurable H := hProd.lintegral_prod_right'
    have L : (∫⁻ u, ∫⁻ v,F (Fin.cons (r*u) (prattFlatStick n (r-r*u) v))
          ∂(Measure.pi fun _ : Fin n => prattUnitUniform) ∂prattUnitUniform) =
          ∫⁻ u,H (r*u) ∂prattUnitUniform := by
      apply lintegral_congr_ae
      have J : ∀ᵐ u ∂prattUnitUniform,u∈Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
      filter_upwards [J] with u hu
      have pos : 0<r-r*u := by nlinarith [mul_pos hr (sub_pos.mpr hu.2)]
      have top : r-r*u≤1 := (sub_le_self _ (mul_nonneg hr.le hu.1.le)).trans hR
      have m : Measurable (fun v => F (Fin.cons (r*u) v)) :=
        (hF.comp (pratt_measurable_tuple_cons n)).comp (measurable_const.prodMk measurable_id)
      exact ih _ pos top _ m
    rw [L,pratt_dilate_lintegral r hr hR H hH]
    apply lintegral_congr
    intro x
    by_cases hx : x∈Ioo 0 r
    · rw [indicator_of_mem hx]
      simp_rw [pratt_real_simplex_raw_cons,if_pos hx,ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),mul_assoc]
      exact (lintegral_const_mul _ ((hProd.comp (measurable_const.prodMk measurable_id)))).symm
    · simp [indicator_of_not_mem hx,pratt_real_simplex_raw_cons,hx]

theorem pratt_flat_stick_map_real_density (n : ℕ) (r : ℝ) (hr : 0<r) (hR : r≤1) :
    (Measure.pi (fun _ : Fin n => prattUnitUniform)).map (prattFlatStick n r) =
      (Measure.pi (fun _ : Fin n => prattUnitUniform)).withDensity
        (fun v => ENNReal.ofReal (prattRealSimplexRaw n r v)) := by
  ext S hS
  have mh : Measurable (S.indicator (fun _ : (Fin n → ℝ) => (1:ℝ≥0∞))) :=
    measurable_const.indicator hS
  have E := pratt_flat_stick_lintegral_density n r hr hR _ mh
  rw [←lintegral_map mh (pratt_flat_stick_measurable n r)] at E
  change _ = ∫⁻ v, ((fun y => ENNReal.ofReal (prattRealSimplexRaw n r y)) *
      S.indicator (fun _ : (Fin n → ℝ) => (1 : ℝ≥0∞))) v
      ∂(Measure.pi fun _ : Fin n => prattUnitUniform) at E
  rw [←lintegral_withDensity_eq_lintegral_mul _ (pratt_raw_measurable n r).ennreal_ofReal mh] at E
  simpa [lintegral_indicator hS] using E

end
end Pratt
#print axioms Pratt.pratt_flat_stick_map_real_density

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Classical
noncomputable section

theorem pratt_flat_stick_list_exact (n : ℕ) (r : ℝ) (v : Fin n → ℝ) :
    List.ofFn (prattFlatStick n r v) = prattFiniteStickList n r v := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => simp [prattFlatStick,prattFiniteStickList,List.ofFn_succ,ih]

theorem pratt_actual_stick_prefix_flat_density (n : ℕ) :
    prattWalkUniformProduct.map (fun U (i : Fin n) => prattLabelStickWeight U i.val) =
      (Measure.pi (fun _ : Fin n => prattUnitUniform)).withDensity
        (fun v => ENNReal.ofReal (prattLabelRealSimplexDensity n v)) := by
  have E : (fun U (i : Fin n) => prattLabelStickWeight U i.val) =
      (prattFlatStick n 1) ∘ (prattUniformPrefix n) := by
    funext U
    apply List.ofFn_injective
    rw [Function.comp_apply,pratt_flat_stick_list_exact,pratt_finite_stick_list_matches_actual_prefix]
    simp only [one_mul]
  rw [E,←Measure.map_map (pratt_flat_stick_measurable n 1) (pratt_uniform_prefix_measurable n),
    pratt_uniform_prefix_actual_product, pratt_flat_stick_map_real_density n 1 zero_lt_one le_rfl]
  rfl

end
end Pratt
#print axioms Pratt.pratt_actual_stick_prefix_flat_density
