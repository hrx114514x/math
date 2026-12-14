import Suite.PrattResumeAttachSmallGroupScale
import Suite.PrattResumeAttachUnion
import Suite.PrattResumeAttachThresholdBudget
import Suite.PrattResumeFrontierDeterministic

namespace Pratt
open Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000

/-- Whole bounded-first attachment contribution, with one negligible
    exception set for all continuation lengths. Inputs encode the actual
    finite path window and the deterministic A(r)-based group mass cap. -/
theorem pratt_attach_bounded_eventual (b F E C K τ : ℝ)
    (hb : 2≤b) (hF : 1≤F) (hE : 1≤E) (hC : 1≤C)
    (hK : 1≤K) (hτ : 1≤τ) (hτ₂ : τ≤2)
    (hCdom : prattSpecialTVConstant K≤C) (hC0 : 0≤prattSpecialTVConstant K) :
    ∃ δ : ℝ, 0<δ ∧ ∃ L₀ : ℝ, ∀ (Q N : ℕ), L₀≤Real.log (Q:ℝ) →
      let L := Real.log (Q:ℝ)
      let U := Real.log L
      let Y := ⌊Real.sqrt L⌋₊
      ∀ (I : ℕ→Finset ℕ) (T J : Finset ℕ) (S : ℕ→ℕ→Finset (List ℕ)),
        3904*Real.log 2≤Real.log (Y:ℝ) → 0<Y → Y<Q →
        prattScale N≤K*Real.log (Y:ℝ) → (∀ i∈T,i ≤ N) →
        (J.card:ℝ)≤13*U →
        (∀ j∈J,1 ≤ j ∧ ((j+1:ℕ):ℝ)≤13*U) →
        (∀ j∈J,∀ i∈I j,12 ≤ i ∧ Real.log (Y:ℝ)≤prattScale i ∧ prattScale i≤(F*E^j)*Real.log (Y:ℝ)) →
        (∀ j∈J,∀ x<Q, S j x⊆prattSpecialPathWordSet ((I j).biUnion prattMultiplierIndex)
           (T.biUnion (fun i=>if i ≤ N then prattMultiplierIndex i else ∅)) Nat.Prime j (Q+1+x)) →
        (∀ j∈J,∀ x<Q,∀ w∈S j x,w.length=j+1 ∧ (∀ m∈w,2≤m) ∧
           ∀ i ≤ w.length,Q<readPrimePath (Q+1+x) (w.take i) ∧
            readPrimePath (Q+1+x) (w.take i)≤Q*Q ∧ (readPrimePath (Q+1+x) (w.take i)).Prime) →
        (∀ j∈J,∀ x<Q,∀ m,∑ w∈(S j x).filter (fun w=>w.head?=m),
          prattAttachTrueWeight (Q+1+x) τ w≤2*L^(1/4-b)) →
        ∃ Bad : Finset ℕ,(Bad.card:ℝ)≤(Q:ℝ)*Real.exp (-δ*L/(2*U)) ∧
          ∀ x<Q,(Q+1+x).Prime→x∉Bad→
           ∑ j∈J,∑ w∈S j x,prattAttachTrueWeight (Q+1+x) τ w < 1/128 := by
  classical
  let A := 20000*Real.exp 12
  let D := 2048*F*E*C
  have hAp : 0<A := by unfold A; positivity
  have hDp : 0<D := by unfold D; positivity
  have hD : 1≤D := by
    have H₀ := mul_le_mul hF hE (by norm_num : (0:ℝ)≤1) (zero_le_one.trans hF)
    have H₁ := mul_le_mul H₀ hC (by norm_num : (0:ℝ)≤1) (mul_nonneg (zero_le_one.trans hF) (zero_le_one.trans hE))
    unfold D
    nlinarith only [H₀,H₁]
  let d := min (1/200000:ℝ) (Real.exp (-2)/(D*A))
  have hd : 0<d := lt_min (by norm_num) (div_pos (Real.exp_pos _) (mul_pos hDp hAp))
  have hd₁ : d≤1 := (min_le_left _ _).trans (by norm_num)
  let θ := A*d
  have hθ : 0≤θ := mul_nonneg hAp.le hd.le
  have hSmall : D*θ≤Real.exp (-2) := by
    have H := (le_div_iff₀ (mul_pos hDp hAp)).mp (min_le_right (1/200000:ℝ) (Real.exp (-2)/(D*A)))
    change d*(D*A)≤_ at H
    unfold θ
    convert H using 1 <;> ring
  have hθ₁ : θ≤1 := by
    have H : θ≤D*θ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hD hθ
    exact H.trans (hSmall.trans (Real.exp_le_one_iff.mpr (by norm_num)))
  have Hcut : ∀ᶠ L : ℝ in atTop, 52*(Real.log L)^2≤d*L := by
    have H := (isLittleO_log_rpow_rpow_atTop (s:=1) 2 (by norm_num)).bound
      (show 0<d/52 by positivity)
    filter_upwards [H,eventually_ge_atTop (1:ℝ)] with L H H₀
    rw [show (Real.log L)^(2:ℝ)=(Real.log L)^2 from Real.rpow_natCast _ 2,Real.rpow_one,
      Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (zero_le_one.trans H₀)] at H
    linarith only [H]
  obtain ⟨L₁,HL₁⟩:=eventually_atTop.mp Hcut
  obtain ⟨L₂,HL₂⟩:=eventually_atTop.mp (pratt_attach_small_groups_eventual b hb)
  let L₀ := max (max L₁ L₂) (10000+Real.exp 2)
  refine ⟨d,hd,L₀,fun Q N hQ=>?_⟩
  dsimp only
  let L := Real.log (Q:ℝ)
  let U := Real.log L
  let Y := ⌊Real.sqrt L⌋₊
  intro I T J S hY hYp hYQ hCap hT hJcard hJ hI hSub hWords hGroups
  have hLbig : 10000+Real.exp 2≤L := (le_max_right _ _).trans hQ
  have hL₄ : 4≤L := by linarith [Real.exp_pos 2]
  have hLp : 0<L := by linarith
  have hU : 1≤U := by
    unfold U
    apply (Real.le_log_iff_exp_le hLp).mpr
    exact (Real.exp_le_exp.mpr (by norm_num : (1:ℝ)≤2)).trans (by linarith only [hLbig])
  have hQp : 0<(Q:ℝ) := by
    have H : 0<Q := by
      by_contra Hfail
      have HE : Q=0 := Nat.eq_zero_of_le_zero (le_of_not_gt Hfail)
      norm_num [L,HE] at hLp
    exact_mod_cast H
  have hQbig : Real.exp (10000+Real.exp 2)≤(Q:ℝ) := (Real.le_log_iff_exp_le hQp).mp hLbig
  have hQ₂ : 2≤Q := by
    have HH : (1:ℝ)<Q := by
      by_contra Hfail
      have HE := Real.log_nonpos hQp.le (le_of_not_gt Hfail)
      change L≤0 at HE
      linarith only [HE,hL₄]
    exact Nat.succ_le_of_lt (by exact_mod_cast HH)
  have hLC := HL₁ L ((le_max_left _ _).trans ((le_max_left _ _).trans hQ))
  have hLC' := HL₂ L ((le_max_right _ _).trans ((le_max_left _ _).trans hQ))
  let c := 2*L^(1/4-b)
  let k (j : ℕ) := ⌊d*L/(((j+1:ℕ):ℝ)*U)⌋₊
  let s (j : ℕ) := (j+1)*k j
  let q (x : ℕ) := Q+1+x
  let Bad (j : ℕ) := (Finset.range Q).filter (fun x=>(q x).Prime ∧
    1/(256*((j+1:ℕ):ℝ)^2)<∑ w∈S j x,prattAttachTrueWeight (q x) τ w)
  have hKj (j : ℕ) (hj : j∈J) := pratt_attach_bounded_k L U d j hU hLp hd (hJ j hj).2
    (by nlinarith only [hLC,sq_nonneg U])
  have hKle (j : ℕ) : (k j:ℝ)≤L := by
    have H : 1≤((j+1:ℕ):ℝ)*U := by
      have HJ : (1:ℝ)≤((j+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos j
      exact one_le_mul_of_one_le_of_one_le HJ hU
    have HP : 0<((j+1:ℕ):ℝ)*U := by linarith
    have H₁ : d*L≤L := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hd₁ hLp.le
    have H₂ : L≤L*(((j+1:ℕ):ℝ)*U) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left H hLp.le
    exact (Nat.floor_le (by positivity)).trans ((div_le_iff₀ HP).mpr (H₁.trans H₂))
  have hBad (j : ℕ) (hj : j∈J) :
      ((Bad j).card:ℝ)≤2*(Q:ℝ)*Real.exp (-2*(s j:ℝ)) := by
    have hR : ((10000*Real.exp 12)*((s j+1:ℕ):ℝ)*U)/L≤θ := by
      have H := mul_le_mul_of_nonneg_left (hKj j hj).2.2.2 (show 0≤10000*Real.exp 12 by positivity)
      unfold θ A
      convert H using 1 <;> ring
    have hSieve : 100000*((s j+1:ℕ):ℝ)*U≤L := by
      have H := (div_le_iff₀ hLp).mp (hKj j hj).2.2.2
      have H' := mul_le_mul_of_nonneg_right (min_le_left (1/200000:ℝ) (Real.exp (-2)/(D*A))) hLp.le
      change d*L≤_ at H'
      nlinarith only [H,H']
    have hPr (x : ℕ) (hx : x∈Bad j) : x<Q ∧ (q x).Prime := by
      exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.1⟩
    exact pratt_attach_bounded_actual_moment Q Y N j (k j) F E C θ τ K c (I j) T (Bad j) (S j)
      (fun x=>prattAttachTrueWeight (q x) τ) hQbig hSieve hF hE hC hθ hθ₁ hSmall hR
      (zero_le_one.trans hτ) hτ₂ hK (by unfold c; positivity) hY hYp hYQ rfl hCap (hI j hj) hT
      hCdom hC0 (Finset.filter_subset _ _) (fun x hx=>(hPr x hx).2) (fun x hx=>hSub j hj x (hPr x hx).1)
      (fun x hx w hw=>(hWords j hj x (hPr x hx).1 w hw).1)
      (fun x hx w hw m hm=>(by decide : 0<2).trans_le ((hWords j hj x (hPr x hx).1 w hw).2.1 m hm))
      (fun x hx w hw=>(hWords j hj x (hPr x hx).1 w hw).2.2)
      (fun x hx w hw i hi=>pratt_quadratic_window_coeff_bound Q (q x) (w.take i) (by unfold q; omega)
        (by linarith only [hL₄]) (((hWords j hj x (hPr x hx).1 w hw).2.2 i hi).2.1))
      (fun x hx w hw=>pratt_attach_true_weight_domination (q x) τ hτ w
        ((hWords j hj x (hPr x hx).1 w hw).2.1))
      (fun x hx=>hGroups j hj x (hPr x hx).1)
      (fun x hx=>by
        have HG := hLC' j (k j) c (hJ j hj).2 (hKle j) (by unfold c; positivity) le_rfl
        have HH := (Finset.mem_filter.mp hx).2.2
        have E₀ : 1/(512*((j+1:ℕ):ℝ)^2)+1/(512*((j+1:ℕ):ℝ)^2)=1/(256*((j+1:ℕ):ℝ)^2) := by ring
        exact ((add_le_add_left HG _).trans_eq E₀).trans HH.le)
  refine ⟨J.biUnion Bad,pratt_attach_exception_union (Q:ℝ) L U d J Bad s hQp.le hU hLC hJcard
    (fun j hj=>(hKj j hj).2.1) hBad,?_⟩
  intro x hx hPr hNE
  have H (j : ℕ) (hj : j∈J) :
      ∑ w∈S j x,prattAttachTrueWeight (q x) τ w≤1/(256*((j+1:ℕ):ℝ)^2) := by
    apply le_of_not_gt
    intro HH
    exact hNE (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx,hPr,HH⟩⟩)
  exact (Finset.sum_le_sum H).trans_lt (pratt_attachment_threshold_budget J (fun j hj=>(hJ j hj).1))

#print axioms pratt_attach_bounded_eventual
end
end Pratt
