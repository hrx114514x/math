import Suite.PrattResumeTinyActualWindows
import Suite.PrattResumeTinyGroupTV
import Suite.PrattResumeTinyLocalWindow

namespace Pratt
open Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3400000

/-- Complete actual second-frontier exceptional estimate for every
    admissible finite collection of stopped words. This part of the
    source proof does not use the external Ford–Konyagin–Luca count. -/
theorem pratt_tiny_second_frontier_with_TV (b η : ℝ) (hb : 1≤b) (hη : 0≤η) (hη' : η≤1/16) :
    ∃ ξ δ : ℝ, 0<ξ ∧ ξ≤1 ∧ 0<δ ∧
      (∀ᶠ u : ℝ in atTop, ∀ h : ℕ, ∀ V : ℝ,
        (h:ℝ)≤ξ*Real.log u → 0≤V → V≤(4*b)*Real.log u →
        2*(max 2 (prattTVConstant 1))^h*V^(1/4:ℝ)≤u^(1/16:ℝ)) ∧
      ∃ L₀ : ℝ, ∀ (Q : ℕ) (hQ : L₀≤Real.log (Q:ℝ))
      (S : ℕ→Finset (List ℕ)),
      (∀ x<Q,∀ w∈S x,
        prattTinyStopped b (Q+1+x) ⌊ξ*Real.log (Real.log ((Q+1+x:ℕ):ℝ))⌋₊ w ∧
        ∀ i ≤ w.length,(readPrimePath (Q+1+x) (w.take i)).Prime) →
      let L := Real.log (Q:ℝ)
      let U := Real.log L
      let Bad := (Finset.range Q).filter (fun x=>(Q+1+x).Prime ∧
        1/Real.log ((Q+1+x:ℕ):ℝ) <
          ∑ w∈S x,prattTinyWeight ((2:ℝ)^η) (Q+1+x) w)
      (Bad.card:ℝ)≤4*(Q:ℝ)*Real.exp (-δ*L/(2*U)) := by
  classical
  let C := max 2 (prattTVConstant 1)
  have hC : 2≤C := le_max_left _ _
  have hC₀ : prattTVConstant 1≤C := le_max_right _ _
  have hb0 : 0≤b := zero_le_one.trans hb
  obtain ⟨ξ,hξ,hξ₁,hCont⟩:=pratt_tiny_continuation_cutoff C (4*b) hC (by linarith)
  obtain ⟨u₀,hu₀⟩:=eventually_atTop.mp hCont
  obtain ⟨L₁,hL₁⟩:=pratt_tiny_actual_windows_eventual b hb0
  let F := 8*b
  let a := ξ/2
  have ha : 0<a := half_pos hξ
  let G := max 1 (prattTVConstant F)
  let A := 140000*Real.exp 12
  have hA : 0<A := by unfold A; positivity
  have hG : 1≤G := le_max_left _ _
  let s := min (1/2:ℝ) (Real.exp (-5/a))
  have hs : 0<s := lt_min (by norm_num) (Real.exp_pos _)
  let δ := min (1/1400000:ℝ) (s/(4*G*A))
  have hδ : 0<δ := lt_min (by norm_num) (div_pos hs (by positivity))
  have hδ₁ : δ≤1 := (min_le_left _ _).trans (by norm_num)
  let rate := A*δ
  have hRate : 0≤rate := mul_nonneg hA.le hδ.le
  have hGR : 4*G*rate≤s := by
    have H := (le_div_iff₀ (show 0<4*G*A by positivity)).mp (min_le_right (1/1400000:ℝ) (s/(4*G*A)))
    unfold rate
    change δ*(4*G*A)≤s at H
    nlinarith only [H]
  have hRate₁ : rate≤1 := by
    have H := mul_le_mul_of_nonneg_right hG hRate
    have H' := (min_le_left (1/2:ℝ) (Real.exp (-5/a)))
    change s≤1/2 at H'
    nlinarith only [H,H',hGR,hRate]
  have hΘ : 4*prattTVConstant F*rate≤s := by
    have H := mul_le_mul_of_nonneg_right (le_max_right 1 (prattTVConstant F)) hRate
    unfold G at hGR
    nlinarith only [hGR,H]
  have hLcut : ∀ᶠ L : ℝ in atTop, 2*(Real.log L)^2≤δ*L := by
    have H := (isLittleO_log_rpow_rpow_atTop (s:=1) 2 (by norm_num)).bound (half_pos hδ)
    filter_upwards [H,eventually_ge_atTop (1:ℝ)] with L HL H1
    have H2 : (Real.log L)^(2:ℝ)=(Real.log L)^2 := Real.rpow_natCast _ 2
    rw [H2,Real.rpow_one,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (zero_le_one.trans H1)] at HL
    linarith only [HL]
  obtain ⟨L₂,hL₂⟩:=eventually_atTop.mp hLcut
  let J₀ := max (15616*Real.log 2) (max (2/ξ) 5)
  let L₀ := max (max u₀ L₁) (max (max L₂ (Real.exp J₀)) (max (64*b+4) (10000+Real.exp 2)))
  refine ⟨ξ,δ,hξ,hξ₁,hδ,hCont,L₀,fun Q Hlarge S hS=>?_⟩
  dsimp only
  let L := Real.log (Q:ℝ)
  let U := Real.log L
  have hU₀ : Real.exp J₀≤L := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans Hlarge))
  have hLp : 0<L := (Real.exp_pos _).trans_le hU₀
  have hU : J₀≤U := (Real.le_log_iff_exp_le hLp).mpr hU₀
  have hU₁ : 1≤U := (by norm_num : (1:ℝ)≤5).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hU))
  have hU' : 15616*Real.log 2≤U := (le_max_left _ _).trans hU
  have hL₀ : 64*b+4≤L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans Hlarge))
  have hL₄ : 4≤L := by linarith only [hL₀,hb]
  have hL₁' : L₁≤L := (le_max_right _ _).trans ((le_max_left _ _).trans Hlarge)
  have hu₀' : u₀≤L := (le_max_left _ _).trans ((le_max_left _ _).trans Hlarge)
  have hCL : 64*b≤L^3 := by
    calc
      _ ≤ L := by linarith only [hL₀]
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_right (show 1≤L^2 by nlinarith only [hL₄,sq_nonneg (L-4)]) hLp.le
        nlinarith only [H]
  have hQp : 0<(Q:ℝ) := by
    have H : 0<Q := by
      by_contra! E
      have E' := Nat.eq_zero_of_le_zero E
      norm_num [L,E'] at hLp
    exact_mod_cast H
  have hQbig : Real.exp (10000+Real.exp 2)≤(Q:ℝ) :=
    (Real.le_log_iff_exp_le hQp).mp
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans Hlarge)))
  let Y := ⌊Real.sqrt L⌋₊
  obtain ⟨N,hYp,hY,hN,hD,hLocal⟩:=pratt_tiny_local_window L b hL₄ hb hU' hCL
  have hYQ : Y<Q := by
    have HY : (Y:ℝ)≤Real.sqrt L := Nat.floor_le (Real.sqrt_nonneg _)
    have HYL : Real.sqrt L≤L := (Real.sqrt_le_left hLp.le).mpr (by nlinarith only [hL₄,sq_nonneg (L-4)])
    have HL := Real.log_le_sub_one_of_pos hQp
    have HYQ : (Y:ℝ)<Q := by change L≤(Q:ℝ)-1 at HL; linarith only [HY.trans HYL,HL]
    exact_mod_cast HYQ
  let n := ⌊12*U⌋₊
  let k := ⌊δ*L/U^2⌋₊
  let h := ⌊ξ*U⌋₊
  let I := Finset.range (N+1)
  have hNN : (n:ℝ)≤13*U := (Nat.floor_le (by positivity)).trans (by linarith only [hU₁])
  have hLcut' : 2*U^2≤δ*L := hL₂ L ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans Hlarge)))
  obtain ⟨hk,hkL,hkE,hkR⟩:=pratt_tiny_k_cutoff L U δ n hLp hU₁ hδ hδ₁ hLcut' hNN
  have hHlow : a*U≤(h:ℝ) := by
    have H := Nat.lt_floor_add_one (ξ*U)
    have H' := (div_le_iff₀ hξ).mp ((le_max_left (2/ξ) 5).trans ((le_max_right _ _).trans hU))
    change ξ*U<(h:ℝ)+1 at H
    unfold a
    nlinarith only [H,H']
  have hSieve : 100000*((n*k+1:ℕ):ℝ)*U≤L := by
    have H := (div_le_iff₀ hLp).mp hkR
    have HH := mul_le_mul_of_nonneg_right (min_le_left (1/1400000:ℝ) (s/(4*G*A))) hLp.le
    change δ*L≤_ at HH
    nlinarith only [H,HH]
  have hR : ((10000*Real.exp 12)*((n*k+1:ℕ):ℝ)*U)/L≤rate := by
    have H := mul_le_mul_of_nonneg_left hkR (show 0≤10000*Real.exp 12 by positivity)
    unfold rate A
    convert H using 1 <;> ring
  have hPref := pratt_tiny_prefactor L ((prattScale N/prattScale 0)^(1/4:ℝ)) k hLp hkL
    (Real.rpow_nonneg (div_nonneg (prattScale_pos _).le (prattScale_pos _).le) _) hD
  let q (x : ℕ) := Q+1+x
  let u (x : ℕ) := Real.log ((q x:ℕ):ℝ)
  let hq (x : ℕ) := ⌊ξ*Real.log (u x)⌋₊
  let τ := (2:ℝ)^η
  let Bad := (Finset.range Q).filter (fun x=>(q x).Prime ∧
    1/u x < ∑ w∈S x,prattTinyWeight τ (q x) w)
  have basic (x : ℕ) (hx : x∈Bad) :
      x<Q ∧ (q x).Prime ∧ Q<q x ∧ q x≤2*Q ∧ L≤u x ∧ u x≤2*L := by
    have HX := Finset.mem_filter.mp hx
    have hX := Finset.mem_range.mp HX.1
    have hq₁ : Q<q x := by unfold q; omega
    have hq₂ : q x≤2*Q := by unfold q; omega
    have hU₀ : L≤u x := Real.log_le_log hQp (by exact_mod_cast hq₁.le)
    have H := Real.log_le_log (show 0<(q x:ℝ) from hQp.trans_le (by exact_mod_cast hq₁.le))
      (show (q x:ℝ)≤2*(Q:ℝ) by exact_mod_cast hq₂)
    rw [Real.log_mul (by norm_num) hQp.ne'] at H
    have Hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    exact ⟨hX,HX.2.1,hq₁,hq₂,hU₀,by change u x≤Real.log 2+L at H; linarith only [H,Hlog,hL₄]⟩
  have hWin (x : ℕ) (hx : x∈Bad) (w : List ℕ) (hw : w∈S x) :
      (w.length:ℝ)≤12*U ∧ (∀ i,readPrimePath (q x) (w.take i)≤Q*Q) ∧
      ∀ m∈w,Real.log (m:ℝ)≤2*b*U := by
    have HB := basic x hx
    have Hlog : 0≤Real.log (u x) := Real.log_nonneg (by linarith only [HB.2.2.2.2.1,hL₄])
    exact hL₁ Q (q x) (hq x) w hL₁' HB.2.2.1 HB.2.2.2.1
      ((Nat.floor_le (mul_nonneg hξ.le Hlog)).trans
        (by simpa using mul_le_mul_of_nonneg_right hξ₁ Hlog))
      (hS x HB.1 w hw).1
  have hFull (x : ℕ) (hx : x∈Bad) (w : List ℕ) (hw : w∈S x) (i : ℕ) (hi : i ≤ w.length) :
      Q<readPrimePath (q x) (w.take i) ∧ readPrimePath (q x) (w.take i)≤Q*Q ∧
      (readPrimePath (q x) (w.take i)).Prime := by
    have HB := basic x hx
    have hM := pratt_tiny_word_multipliers b (q x) w (hS x HB.1 w hw).1.1
    have H := primePath_doubling (w.take i) (q x) (fun m hm=>hM _ (List.mem_of_mem_take hm))
    have HQ : q x≤(2:ℕ)^(w.take i).length*q x := by
      simpa only [one_mul] using Nat.mul_le_mul_right (q x) (show 1≤(2:ℕ)^(w.take i).length from Nat.one_le_iff_ne_zero.mpr (by positivity))
    exact ⟨HB.2.2.1.trans_le (HQ.trans H),(hWin x hx w hw).2.1 i,(hS x HB.1 w hw).2 i hi⟩
  have hMult (x : ℕ) (hx : x∈Bad) (w : List ℕ) (hw : w∈S x) (m : ℕ) (hm : m∈w) :
      m∈I.biUnion (fun i=>if prattScale i≤F*Real.log (Y:ℝ) then prattMultiplierIndex i else ∅) :=
    hLocal m (pratt_tiny_word_multipliers b (q x) w (hS x (basic x hx).1 w hw).1.1 m hm)
      ((hWin x hx w hw).2.2 m hm)
  have hGroup (x : ℕ) (hx : x∈Bad) (r : Option ℕ) :
      (∑ w∈(S x).filter (fun w=>prattTinyWordFirst (prattTinyMark (q x)) (q x) w=r),
        prattTinyWeight τ (q x) w) ≤ 1/L^3 := by
    have HB := basic x hx
    have HLog : U≤Real.log (u x) := Real.log_le_log hLp HB.2.2.2.2.1
    have hUlog : 0≤Real.log (u x) := Real.log_nonneg (by linarith only [HB.2.2.2.2.1,hL₄])
    have Hcap : prattScale N/prattScale 0≤4*b*Real.log (u x) := by
      apply (div_le_iff₀ (prattScale_pos _)).mpr
      have hV : 2*b*U ≤ 2*b*Real.log (u x) :=
        mul_le_mul_of_nonneg_left HLog (by positivity)
      have H := mul_le_mul_of_nonneg_left (prattScale_half_le 0)
        (show 0≤4*b*Real.log (u x) by positivity)
      exact (hN.trans hV).trans (by nlinarith only [H])
    have HU : 1≤u x := by linarith only [HB.2.2.2.2.1,hL₄]
    have hCut := hu₀ (u x) (hu₀'.trans HB.2.2.2.2.1) (hq x) (prattScale N/prattScale 0)
      (Nat.floor_le (by positivity)) (div_nonneg (prattScale_pos _).le (prattScale_pos _).le) Hcap
    have HR := pratt_tiny_group_mass_from_actual_TV Q (q x) (hq x) b η C I N (S x) r
      HB.2.1 HU hη hη' hC hC₀
      (fun i hi=>Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hCut
      (fun w hw=>(hS x HB.1 w hw).1)
      (fun w hw m hm=>by
        obtain ⟨i,hi,hm'⟩:=Finset.mem_biUnion.mp (hMult x hx w hw m hm)
        refine Finset.mem_biUnion.mpr ⟨i,hi,?_⟩
        split at hm'
        · exact hm'
        · simp at hm') (hFull x hx)
    have H := Real.rpow_le_rpow_of_nonpos hLp HB.2.2.2.2.1 (by norm_num : (-3:ℝ)≤0)
    rw [Real.rpow_neg hLp.le,show L^(3:ℝ)=L^3 from Real.rpow_natCast L 3,←one_div] at H
    exact HR.trans H
  have hτ₂ : τ≤2 := by
    unfold τ
    have H := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (show η≤1 by linarith only [hη'])
    simpa only [Real.rpow_one] using H
  have Hactual := pratt_tiny_actual_moment Q Y N n k h F τ rate a (1/L^3) I Bad S
    (fun x=>prattTinyMark (q x)) (fun x=>prattTinyWeight τ (q x))
    hQbig hk ha (by positivity) (by unfold F; linarith) (by positivity)
    hτ₂
    hY hYp hYQ rfl (fun i hi=>Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    hRate hRate₁ (hΘ.trans (min_le_left _ _)) (hΘ.trans (min_le_right _ _)) hHlow
    hSieve hR hPref (Finset.filter_subset _ _)
    (fun x hx=>by
      have HB := basic x hx
      have HQreal : (1:ℝ)<Q := by
        by_contra! H
        have HEL := Real.log_nonpos (by positivity : 0≤(Q:ℝ)) H
        change L≤0 at HEL
        linarith only [HEL,hL₄]
      have HQ : 2≤Q := Nat.succ_le_of_lt (by exact_mod_cast HQreal)
      exact ⟨HB.2.1,HB.2.2.2.1.trans (Nat.mul_le_mul_right Q HQ)⟩)
    (fun x hx w hw=>by
      have HH := (hS x (basic x hx).1 w hw).1
      have Hq : h≤hq x := Nat.floor_mono
        (mul_le_mul_of_nonneg_left (Real.log_le_log hLp (basic x hx).2.2.2.2.1) hξ.le)
      refine ⟨Nat.le_floor (hWin x hx w hw).1,?_,Hq.trans HH.2.2.1⟩
      intro E
      have H := HH.2.1
      simp [E] at H)
    (fun x hx w hw=>by
      have HH := (hS x (basic x hx).1 w hw).1
      have Hq : h≤hq x := Nat.floor_mono
        (mul_le_mul_of_nonneg_left (Real.log_le_log hLp (basic x hx).2.2.2.2.1) hξ.le)
      obtain ⟨r,hr⟩:=pratt_tiny_stopped_frontier_reached _ _ _ _ HH
      have HP : w.take (w.length-hq x) <+: w.take (w.length-h) := by
        have E : (w.take (w.length-h)).take (w.length-hq x)=w.take (w.length-hq x) := by
          rw [List.take_take,Nat.min_eq_left (Nat.sub_le_sub_left Hq _)]
        exact E ▸ List.take_prefix _ _
      exact ⟨r,pratt_tiny_first_prefix _ _ _ _ _ HP hr⟩)
    (fun x hx w hw m hm=> (by decide : 0<2).trans_le
      (pratt_tiny_word_multipliers b (q x) w (hS x (basic x hx).1 w hw).1.1 m hm))
    hMult hFull
    (fun x hx w hw i hi=>pratt_quadratic_window_coeff_bound Q (q x) (w.take i)
      (by unfold q; omega) (by linarith only [hL₄]) ((hWin x hx w hw).2.1 i))
    (fun x hx w hw=>pratt_tiny_true_weight_domination (q x) τ w (basic x hx).2.1.pos
      (by positivity) (pratt_tiny_word_multipliers b (q x) w (hS x (basic x hx).1 w hw).1.1))
    hGroup
    (fun x hx=>by
      simpa only [mul_one_div] using pratt_tiny_deleted_mass L (u x) _ k hL₄
        (basic x hx).2.2.2.2.1 (basic x hx).2.2.2.2.2 hkL (Finset.mem_filter.mp hx).2.2)
  change (Bad.card:ℝ)≤4*(Q:ℝ)*Real.exp (-δ*L/(2*U))
  exact Hactual.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by
      change -U*(k:ℝ)≤_
      convert neg_le_neg hkE using 1 <;> ring)) (by positivity))

#print axioms pratt_tiny_second_frontier_with_TV
end
end Pratt
