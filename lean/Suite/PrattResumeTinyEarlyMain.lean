import Suite.PrattResumeTinyEarlyWindows

namespace Pratt
open Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000

/-- Full early tiny-run mass A(q), for literal actual prime words,
    conditional on the one external FKL chain-count statement. The
    same uniform short continuation condition can be used by F(q). -/
theorem pratt_manuscript_early_tiny_mass (b η C₀ C ξ : ℝ)
    (hb : 1≤b) (hη : 0<η) (hη₁ : η≤1) (hSmall : 2*η*(b+5)≤1/16)
    (hC₀ : 0≤C₀) (hC : 2≤C) (hC' : prattTVConstant 1≤C)
    (hξ : 0<ξ) (hξ₁ : ξ≤1)
    (hCont : ∀ᶠ u : ℝ in atTop, ∀ h : ℕ, ∀ V : ℝ,
      (h:ℝ)≤ξ*Real.log u → 0≤V → V≤(4*b)*Real.log u →
      2*C^h*V^(1/4:ℝ)≤u^(1/16:ℝ))
    (H : PrattFKLCount η C₀) :
    ∃ U₀ : ℝ, ∀ q : ℕ, q.Prime → 2<q → U₀≤Real.log (q:ℝ) →
      ∀ Before After : Finset (List ℕ),
      (∀ w∈Before,prattTinyBefore b q w ∧ ∀ i ≤ w.length,(readPrimePath q (w.take i)).Prime) →
      (∀ w∈After,prattTinyAfterEarly b q ⌊ξ*Real.log (Real.log (q:ℝ))⌋₊ w ∧
        ∀ i ≤ w.length,(readPrimePath q (w.take i)).Prime) →
      (∑ w∈Before,prattTinyWeight ((2:ℝ)^η) q w) +
        (∑ w∈After,prattTinyWeight ((2:ℝ)^η) q w) ≤ (Real.log (q:ℝ))^(1/4:ℝ) := by
  classical
  have hb₀ : 0≤b := zero_le_one.trans hb
  obtain ⟨u₀,hN⟩:=pratt_tiny_early_mass_from_FKL η C₀ b hη hη₁ hb₀ hC₀ hSmall H
  obtain ⟨u₁,hL⟩:=pratt_tiny_actual_windows_eventual b hb₀
  obtain ⟨u₂,hTV⟩:=eventually_atTop.mp hCont
  let U₀ := max (max u₀ u₂) (max (u₁+1) (max ((2:ℝ)^b+1) (Real.exp 1)))
  refine ⟨U₀,fun q hq hq' hU Before After hBefore hAfter=>?_⟩
  let u := Real.log (q:ℝ)
  let h := ⌊ξ*Real.log u⌋₊
  let τ := (2:ℝ)^η
  let Q := q-1
  have hu : Real.exp 1≤u := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hU))
  have hup : 0<u := (Real.exp_pos _).trans_le hu
  have hu₁ : 1≤Real.log u := by rw [←Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hu
  have hu' : 1≤u := (Real.one_le_exp (by norm_num)).trans hu
  have hu₀ : u₀≤u := (le_max_left _ _).trans ((le_max_left _ _).trans hU)
  have hQ : Q<q := by unfold Q; omega
  have hQ' : q≤2*Q := by unfold Q; omega
  have hQp : 0<(Q:ℝ) := by exact_mod_cast (show 0<Q by unfold Q; omega)
  have hqL : u≤Real.log (Q:ℝ)+1 := by
    have HH := Real.log_le_log (by exact_mod_cast hq.pos) (show (q:ℝ)≤2*(Q:ℝ) by exact_mod_cast hQ')
    rw [Real.log_mul (by norm_num) hQp.ne'] at HH
    have H₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    change u≤Real.log 2+Real.log (Q:ℝ) at HH
    linarith only [HH,H₂]
  have hL₀ : u₁≤Real.log (Q:ℝ) := by
    have H : u₁+1≤u := (le_max_left _ _).trans ((le_max_right _ _).trans hU)
    linarith only [H,hqL]
  have hOver : (2:ℝ)^b+1≤u := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hU))
  have hLogQ : Real.log (Q:ℝ)≤u := Real.log_le_log hQp (by exact_mod_cast hQ.le)
  have hUQp : 0<Real.log (Q:ℝ) := Real.log_pos (by exact_mod_cast (show 1<Q by unfold Q; omega))
  have hULQ : Real.log (Real.log (Q:ℝ))≤Real.log u := Real.log_le_log hUQp hLogQ
  have hH : (h:ℝ)≤ξ*Real.log u := Nat.floor_le (by positivity)
  have hH' : (h:ℝ)≤Real.log u := hH.trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hξ₁ (show 0≤Real.log u by linarith))
  have hWindows (w : List ℕ) (hw : w∈After) :
      (∀ i,readPrimePath q (w.take i)≤Q*Q) ∧ ∀ m∈w,Real.log (m:ℝ)≤2*b*Real.log u := by
    obtain ⟨j,hj,hs⟩:=(hAfter w hw).1
    have hj' : (j:ℝ)≤Real.log u := (show (j:ℝ)≤h by exact_mod_cast hj.le).trans hH'
    have HH := hL Q q j w hL₀ hQ hQ' hj' hs
    refine ⟨HH.2.1,fun m hm=>(HH.2.2 m hm).trans ?_⟩
    exact mul_le_mul_of_nonneg_left hULQ (by positivity)
  have hExists (w : List ℕ) (hw : w∈After) :
      ∃ u v : List ℕ,u++v=w ∧ v.length<h ∧
      (∀ m∈u,2≤m) ∧ (∀ n ≤ u.length,(readPrimePath q (u.take n)).Prime) ∧
      (readPrimePath q u:ℝ)/(q:ℝ)≤(Real.log (q:ℝ))^(b+5) :=
    pratt_tiny_early_after_prefix Q q h b (by omega) hb₀ hOver hQp hQ.le w
      (hAfter w hw).1 (fun i _=>(hWindows w hw).1 i) (hAfter w hw).2
  choose pre tail hSplit hShort hPreM hPreP hPreR using hExists
  -- Extend witness choices to all word values; only After's members are used.
  let pre₀ (w : List ℕ) := if h : w∈After then pre w h else []
  let tail₀ (w : List ℕ) := if h : w∈After then tail w h else []
  have hSplit₀ (w : List ℕ) (hw : w∈After) : pre₀ w++tail₀ w=w := by
    simpa [pre₀,tail₀,hw] using hSplit w hw
  have hPre (v : List ℕ) (hv : v∈After.image pre₀) :
      (∀ m∈v,2≤m) ∧ (∀ n ≤ v.length,(readPrimePath q (v.take n)).Prime) ∧
      (readPrimePath q v:ℝ)/(q:ℝ)≤u^(b+5) := by
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
    simpa [pre₀,hw] using ⟨hPreM w hw,hPreP w hw,hPreR w hw⟩
  let V := 2*b*Real.log u
  have hV : Real.log 2≤V := by
    have H := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    unfold V
    have H' := mul_le_mul hb hu₁ (by norm_num : (0:ℝ)≤1) hb₀
    nlinarith only [H,H']
  obtain ⟨N,hNcap,hCover⟩:=pratt_multiplier_finite_cap V hV
  let I := Finset.range (N+1)
  have hNV : prattScale N/prattScale 0≤4*b*Real.log u := by
    apply (div_le_iff₀ (prattScale_pos _)).mpr
    have H := mul_le_mul_of_nonneg_left (prattScale_half_le 0)
      (show 0≤4*b*Real.log u by positivity)
    exact hNcap.trans (by unfold V; nlinarith only [H])
  have hTV' := hTV u ((le_max_right _ _).trans ((le_max_left _ _).trans hU)) h (prattScale N/prattScale 0)
    hH (div_nonneg (prattScale_pos _).le (prattScale_pos _).le) hNV
  have hτ₂ : τ≤2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hη₁
  have Hafter (p : List ℕ) (hp : p∈After.image pre₀) :
      ∑ v∈((After.filter fun w=>pre₀ w=p).image tail₀),prattTinyWeight τ (readPrimePath q p) v≤u^(1/16:ℝ) := by
    let A := (After.filter fun w=>pre₀ w=p).image tail₀
    let r := readPrimePath q p
    let B (i : ℕ) := A.filter (fun v=>v.length=i)
    have hPq := (hPre p hp).2.1 p.length le_rfl
    rw [List.take_length] at hPq
    have hA (v : List ℕ) (hv : v∈A) :
        v.length<h ∧ v∈prattPathWordSet (I.biUnion prattMultiplierIndex) Nat.Prime v.length r ∧
        ∀ m∈v,2≤m := by
      obtain ⟨w,hw,HE⟩:=Finset.mem_image.mp hv
      obtain ⟨hwA,hwp⟩:=Finset.mem_filter.mp hw
      have HS : p++v=w := by rw [←hwp,←HE,hSplit₀ w hwA]
      have hVlen : v.length<h := by rw [←HE]; simpa [tail₀,hwA] using hShort w hwA
      obtain ⟨j,hj,hStop⟩:=(hAfter w hwA).1
      have hMw (m : ℕ) (hm : m∈v) : m∈w := by rw [←HS]; exact List.mem_append_right _ hm
      have HM (m : ℕ) (hm : m∈v) : 2≤m := pratt_tiny_word_multipliers b q w hStop.1 m (hMw m hm)
      have HmI (m : ℕ) (hm : m∈v) : m∈I.biUnion prattMultiplierIndex := by
        obtain ⟨i,hi,hmi⟩:=hCover m (HM m hm) ((hWindows w hwA).2 m (hMw m hm))
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),hmi⟩
      have Hp (i : ℕ) (hi : i ≤ v.length) : (readPrimePath r (v.take i)).Prime := by
        have H := congrArg List.length HS
        rw [List.length_append] at H
        have HP := (hAfter w hwA).2 (p.length+i) (by omega)
        have HE' : w.take (p.length+i)=p++v.take i := by
          have H₁ : p.take (p.length+i)=p := List.take_of_length_le (by omega)
          rw [←HS,List.take_append_eq_append_take,H₁,Nat.add_sub_cancel_left]
        rwa [HE',readPrimePath_append] at HP
      exact ⟨hVlen,pratt_prime_prefix_words_mem _ r v HmI Hp,HM⟩
    have HH := pratt_prime_tiny_continuations_total I (Finset.range (h+1)) N h r τ C B
      (fun i hi=>Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      (fun i hi=>Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hPq (by positivity) hτ₂ hC hC'
      (fun i hi v hv=>by
        have H := Finset.mem_filter.mp hv
        rw [←H.2]
        exact (hA v H.1).2.1)
      (fun i hi v hv=>(hA v (Finset.mem_filter.mp hv).1).2.2)
    change (∑ v∈A,prattTinyWeight τ r v)≤u^(1/16:ℝ)
    rw [←Finset.sum_fiberwise_of_maps_to
      (show ∀ v∈A,v.length∈Finset.range (h+1) from
        fun v hv=>Finset.mem_range.mpr ((hA v hv).1.trans (Nat.lt_succ_self _)))]
    exact HH.trans hTV'
  apply hN q hq hq' hu₀ Before After pre₀ tail₀ ?_ hSplit₀ hPre Hafter
  intro w hw
  have H := (hBefore w hw).1.2 w.length le_rfl
  rw [List.take_length] at H
  have HE : u^4≤u^(b+5) := by
    rw [←Real.rpow_natCast u 4]
    exact Real.rpow_le_rpow_of_exponent_le hu' (by norm_num; linarith only [hb])
  exact ⟨pratt_tiny_word_multipliers b q w (hBefore w hw).1.1,(hBefore w hw).2,H.le.trans HE⟩

#print axioms pratt_manuscript_early_tiny_mass
end
end Pratt
