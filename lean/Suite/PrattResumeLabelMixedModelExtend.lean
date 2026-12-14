import Suite.PrattResumeLabelMixedComplexExact
import Suite.PrattResumeLabelPairLogInterval
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000

theorem pratt_label_complex_models_extend (B : ℝ) (hB : 0<B) :
    ∃ K : ℝ,0<K ∧ ∀ a b : ℝ,0≤a→a≤b→∀ F G : ℕ→ℂ,
      (∀ q,q.Prime→‖F q‖≤B*Real.log (q:ℝ)) →
      (∀ q,q.Prime→‖G q‖≤B*Real.log (q:ℝ)) →
      ‖prattLabelComplexDiagonalModel ⌊Real.exp b⌋₊ F G-
        prattLabelComplexDiagonalModel ⌊Real.exp a⌋₊ F G‖≤K*(1+b)*(1+b-a) ∧
      ‖prattLabelComplexOffDiagonalModel ⌊Real.exp b⌋₊ F G-
        prattLabelComplexOffDiagonalModel ⌊Real.exp a⌋₊ F G‖≤K*(1+b)*(1+b-a) := by
  obtain ⟨K,hK,HK⟩:=pratt_label_log_interval_any
  obtain ⟨L,hL,HL⟩:=pratt_label_pair_log_interval
  refine ⟨B^2*(K+L),by positivity,?_⟩
  intro a b ha hab F G hF hG
  let N := ⌊Real.exp a⌋₊
  let M := ⌊Real.exp b⌋₊
  let P := prattLabelExpPrimeCut a
  let Q := prattLabelExpPrimeCut b
  let S := prattLabelPrimePairCut N
  let T := prattLabelPrimePairCut M
  have hb : 0≤b := ha.trans hab
  have hNM : N≤M := Nat.floor_mono (Real.exp_le_exp.mpr hab)
  have hPQ : P⊆Q := fun q hq=>Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2.trans hNM⟩,(Finset.mem_filter.mp hq).2⟩
  have hST : S⊆T := by
    intro z hz
    obtain ⟨hZ,hne,hD⟩:=Finset.mem_filter.mp hz
    obtain ⟨h₁,h₂⟩:=Finset.mem_product.mp hZ
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hPQ h₁,hPQ h₂⟩,hne,hD.trans hNM⟩
  have hOne (q : ℕ) (hq : q.Prime) : (1:ℝ)<q := by exact_mod_cast hq.one_lt
  have hDen (q : ℕ) (hq : q.Prime) : ‖((q:ℝ):ℂ)-1‖=(q:ℝ)-1 := by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hOne q hq])]
  have hMember (q : ℕ) (hq : q.Prime) (v : ℝ) :
      q∈prattLabelExpPrimeCut v↔Real.log (q:ℝ)≤v := by
    have hq₀ : 0<(q:ℝ) := by linarith [hOne q hq]
    simp only [prattLabelExpPrimeCut,Finset.mem_filter,Finset.mem_Icc,hq,
      show 1≤q from hq.pos,true_and,and_true,Nat.le_floor_iff (Real.exp_pos _).le]
    exact ⟨fun hq=>Real.exp_le_exp.mp ((Real.exp_log hq₀).le.trans hq),
      fun hq=>(Real.exp_log hq₀).symm.le.trans (Real.exp_le_exp.mpr hq)⟩
  constructor
  · let w (q : ℕ) := F q*star (G q)/(((q:ℝ):ℂ)-1)
    have hΔ := Finset.sum_sdiff (f:=w) hPQ
    change ‖(∑ q∈Q,w q)-(∑ q∈P,w q)‖≤_
    rw [show (∑ q∈Q,w q)-(∑ q∈P,w q)=∑ q∈(Q \ P),w q by linear_combination -hΔ]
    refine (norm_sum_le _ _).trans ?_
    have hp (q : ℕ) (hq : q∈(Q \ P)) :
        q.Prime ∧ a<Real.log (q:ℝ) ∧ Real.log (q:ℝ)≤b := by
      obtain ⟨hq,hq'⟩:=Finset.mem_sdiff.mp hq
      have hqP := (Finset.mem_filter.mp hq).2
      exact ⟨hqP,lt_of_not_ge (fun h=>hq' ((hMember q hqP a).mpr h)),(hMember q hqP b).mp hq⟩
    have hBD :
        (∑ q∈(Q \ P), ‖w q‖)≤(B^2*b)*(∑ q∈(Q \ P),Real.log (q:ℝ)/((q:ℝ)-1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro q hq
      have H := hp q hq
      have hLq : 0≤Real.log (q:ℝ) := Real.log_nonneg (hOne q H.1).le
      unfold w
      rw [norm_div,norm_mul,norm_star,hDen q H.1,←mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by linarith [hOne q H.1])
      refine (mul_le_mul (hF q H.1) (hG q H.1) (norm_nonneg _) (by positivity)).trans ?_
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg B) hLq) (show 0≤b-Real.log (q:ℝ) by linarith [H.2.2])]
    refine hBD.trans ((mul_le_mul_of_nonneg_left (HK ((Q \ P)) a b hab hp) (by positivity)).trans ?_)
    have hE := mul_nonneg (sq_nonneg B) (show 0≤1+b-a by linarith)
    have hT : 0≤K+L*(1+b) := by positivity
    nlinarith only [mul_nonneg hE hT]
  · let w (z : ℕ×ℕ) := F z.1/(((z.1:ℝ):ℂ)-1)*star (G z.2/(((z.2:ℝ):ℂ)-1))
    have hΔ := Finset.sum_sdiff (f:=w) hST
    change ‖(∑ z∈T,w z)-(∑ z∈S,w z)‖≤_
    rw [show (∑ z∈T,w z)-(∑ z∈S,w z)=∑ z∈(T \ S),w z by linear_combination -hΔ]
    refine (norm_sum_le _ _).trans ?_
    have hSub : (T \ S)⊆prattLabelPrimePairLogBand a b := by
      intro z hz
      obtain ⟨hT,hS'⟩:=Finset.mem_sdiff.mp hz
      obtain ⟨hPQ',hne,hM⟩:=Finset.mem_filter.mp hT
      obtain ⟨hq,hr⟩:=Finset.mem_product.mp hPQ'
      have hqP := (Finset.mem_filter.mp hq).2
      have hrP := (Finset.mem_filter.mp hr).2
      have hp : 0<(z.1:ℝ) := by linarith [hOne z.1 hqP]
      have hq' : 0<(z.2:ℝ) := by linarith [hOne z.2 hrP]
      have hBoth (v : ℝ) :
          z.1*z.2≤⌊Real.exp v⌋₊ ↔ Real.log (z.1:ℝ)+Real.log (z.2:ℝ)≤v := by
        rw [Nat.le_floor_iff (Real.exp_pos _).le,Nat.cast_mul,←Real.log_mul hp.ne' hq'.ne']
        change _≤_ ↔ Real.log ((z.1:ℝ)*(z.2:ℝ))≤v
        exact ⟨fun hh=>Real.exp_le_exp.mp ((Real.exp_log (mul_pos hp hq')).le.trans hh),
          fun hh=>(Real.exp_log (mul_pos hp hq')).symm.le.trans (Real.exp_le_exp.mpr hh)⟩
      change z∈(Q×ˢQ).filter (fun z=>a<Real.log (z.1:ℝ)+Real.log (z.2:ℝ) ∧ Real.log (z.1:ℝ)+Real.log (z.2:ℝ)≤b)
      refine Finset.mem_filter.mpr ⟨hPQ',?_,(hBoth b).mp hM⟩
      by_contra! hh
      have hN := (hBoth a).mpr hh
      apply hS'
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,hne,hN⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqP.pos,
          (Nat.le_mul_of_pos_right z.1 hrP.pos).trans hN⟩,hqP⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrP.pos,
          (Nat.le_mul_of_pos_left z.2 hqP.pos).trans hN⟩,hrP⟩
    let f (z : ℕ×ℕ) := (Real.log (z.1:ℝ)/((z.1:ℝ)-1))*(Real.log (z.2:ℝ)/((z.2:ℝ)-1))
    have hPr (z : ℕ×ℕ) (hz : z∈prattLabelPrimePairLogBand a b) : z.1.Prime ∧ z.2.Prime := by
      have H := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
      exact ⟨(Finset.mem_filter.mp H.1).2,(Finset.mem_filter.mp H.2).2⟩
    have hf (z : ℕ×ℕ) (hz : z∈prattLabelPrimePairLogBand a b) : 0≤f z := by
      obtain ⟨hp,hq⟩:=hPr z hz
      have h₁ := hOne z.1 hp
      have h₂ := hOne z.2 hq
      unfold f
      exact mul_nonneg (div_nonneg (Real.log_nonneg h₁.le) (by linarith))
        (div_nonneg (Real.log_nonneg h₂.le) (by linarith))
    calc
      _ ≤ ∑ z∈(T \ S),B^2*f z := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨hp,hq⟩:=hPr z (hSub hz)
        have h₁ := hOne z.1 hp
        have h₂ := hOne z.2 hq
        unfold w f
        rw [norm_mul,norm_star,norm_div,norm_div,hDen _ hp,hDen _ hq]
        have hF' := div_le_div_of_nonneg_right (hF _ hp) (show 0≤(z.1:ℝ)-1 by linarith)
        have hG' := div_le_div_of_nonneg_right (hG _ hq) (show 0≤(z.2:ℝ)-1 by linarith)
        exact (mul_le_mul hF' hG' (div_nonneg (norm_nonneg _) (by linarith))
          (div_nonneg (mul_nonneg hB.le (Real.log_nonneg h₁.le)) (by linarith))).trans_eq (by ring)
      _ ≤ ∑ z∈prattLabelPrimePairLogBand a b,B^2*f z :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun z hz _=>mul_nonneg (sq_nonneg _) (hf z hz))
      _ ≤ B^2*(L*(1+b)*(1+b-a)) := by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (HL a b hb hab) (sq_nonneg _)
      _ ≤ _ := by
        have h := mul_nonneg (mul_nonneg (sq_nonneg B) hK.le)
          (mul_nonneg (show 0≤1+b by linarith) (show 0≤1+b-a by linarith))
        nlinarith only [h]

#print axioms pratt_label_complex_models_extend
end
end Pratt
