import Suite.PrattResumeAttachBoundedEventual
import Suite.PrattResumeAttachSmallFirstWindows
import Suite.PrattResumeAttachMultiplierBands
import Suite.PrattResumeAttachGroupActual
import Suite.PrattResumeAttachDrop
import Suite.PrattResumeTinyPrimeContinuation

namespace Pratt
open Filter
open scoped BigOperators
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000

def prattAttachSmallWord (b : ℝ) (h : ℕ→ℕ) (Q q : ℕ) (w : List ℕ) : Prop :=
  q.Prime ∧ ∃ m v, w=m::v ∧ 2≤m ∧ (Real.log (q:ℝ))^b<(m:ℝ) ∧
    Real.log (m:ℝ)≤Real.sqrt (Real.log (Q:ℝ)) ∧ v≠[] ∧ prattEarlyWord b h (m*q+1) v

private theorem pratt_attachment_index_mass_exact (I T : Finset ℕ) (τ : ℝ) (j q : ℕ) :
    (∑ w∈prattSpecialPathWordSet (I.biUnion prattMultiplierIndex) (T.biUnion prattMultiplierIndex) Nat.Prime j q,
        (w.map (fun m : ℕ=>τ/(m:ℝ))).prod) =
    prattIndexedPathMass prattMultiplierIndex Nat.Prime (fun m : ℕ=>τ/(m:ℝ)) I T j q := by
  classical
  have hLinear (F : ℕ→List ℕ→ℝ) (n : ℕ) :
      prattIndexSum T n (fun v=>∑ i∈I,F i v)=∑ i∈I,prattIndexSum T n (F i) := by
    induction n generalizing F with
    | zero => rfl
    | succ n ih =>
      simp only [prattIndexSum,ih]
      rw [Finset.sum_comm]
  rw [pratt_special_path_word_mass_exact _ _ _ (fun _=>Finset.Subset.rfl)]
  unfold prattIndexedPathMass
  have H (v : List ℕ) :
      prattSpecialFirstMass (I.biUnion prattMultiplierIndex) prattMultiplierIndex Nat.Prime
        (fun m : ℕ=>τ/(m:ℝ)) v q =
      ∑ i∈I,prattPathMass prattMultiplierIndex Nat.Prime (fun m : ℕ=>τ/(m:ℝ)) (i::v) q := by
    unfold prattSpecialFirstMass
    rw [Finset.filter_biUnion,Finset.sum_biUnion]
    · rfl
    · intro a ha b hb he
      exact (pratt_multiplier_index_disjoint a b he).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  simp_rw [H]
  exact hLinear _ _

 theorem pratt_attach_small_actual (b τ : ℝ) (hb : 2≤b) (hτ : 1≤τ) (hτ₂ : τ≤2)
    (h : ℕ→ℕ) (hh : ∀ q : ℕ,1≤Real.log (q:ℝ) → (h q:ℝ)≤Real.log (Real.log (q:ℝ)))
    (U₀ : ℝ)
    (HA : ∀ q : ℕ, q.Prime → 2<q → U₀≤Real.log (q:ℝ) →
      ∀ Before After : Finset (List ℕ),
      (∀ w∈Before,prattTinyBefore b q w ∧ ∀ i ≤ w.length,(readPrimePath q (w.take i)).Prime) →
      (∀ w∈After,prattTinyAfterEarly b q (h q) w ∧ ∀ i ≤ w.length,(readPrimePath q (w.take i)).Prime) →
      (∑ w∈Before,prattTinyWeight τ q w)+(∑ w∈After,prattTinyWeight τ q w)≤(Real.log (q:ℝ))^(1/4:ℝ)) :
    ∃ δ L₀ : ℝ, 0<δ ∧ ∀ Q : ℕ,L₀≤Real.log (Q:ℝ) →
      ∀ S : ℕ→Finset (List ℕ), (∀ x<Q,∀ w∈S x,prattAttachSmallWord b h Q (Q+1+x) w) →
      ∃ Bad : Finset ℕ,(Bad.card:ℝ)≤(Q:ℝ)*Real.exp (-δ*Real.log (Q:ℝ)/(2*Real.log (Real.log (Q:ℝ)))) ∧
      ∀ x<Q,(Q+1+x).Prime→x∉Bad→∑ w∈S x,prattAttachTrueWeight (Q+1+x) τ w≤1/64 := by
  classical
  let K := 16*b
  let C := max 1 (prattSpecialTVConstant K)
  let F := max 1 (32*b*(128*prattTVConstant 1)^4)
  let E := max 1 ((2*prattTVConstant 1)^4)
  have hb₀ : 0≤b := by linarith
  have hK : 1≤K := by unfold K; linarith
  have hC₀ : 0≤prattSpecialTVConstant K := by
    have hk := zero_le_one.trans hK
    have hA : 0≤prattPathSieveConstant := by
      unfold prattPathSieveConstant
      have HH := Real.log_pos (by norm_num : (1:ℝ)<2)
      positivity
    have hD := sub_pos.mpr prattDescentBase_lt_one
    unfold prattSpecialTVConstant prattExplicitPathRateConstant
    dsimp only
    positivity
  obtain ⟨δ,hδ,L₁,HB⟩:=pratt_attach_bounded_eventual b F E C K τ hb
    (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) hK hτ hτ₂ (le_max_right _ _) hC₀
  obtain ⟨L₂,HW⟩:=pratt_attach_small_first_windows b hb₀
  let L₀ := max (max (max L₁ L₂) U₀) (max 4 (Real.exp (20000*Real.log 2)))
  refine ⟨δ,L₀,hδ,fun Q hL S hS=>?_⟩
  let L := Real.log (Q:ℝ)
  let U := Real.log L
  let Y := ⌊Real.sqrt L⌋₊
  let q (x : ℕ) := Q+1+x
  have hL₁ : L₁≤L := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have hL₂ : L₂≤L := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have hL₀ : U₀≤L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have h4 : 4≤L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLpos : 0<L := by linarith
  have hU : 20000*Real.log 2≤U := by
    rw [←Real.log_exp (20000*Real.log 2)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hℓ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hU₁ : 1≤U := by have H := prattScale_half_le 0; norm_num [prattScale] at H; linarith only [H,hU]
  have hQp : 0<(Q:ℝ) := by
    exact_mod_cast (show 0<Q by
      by_contra H
      have E : Q=0 := Nat.eq_zero_of_le_zero (le_of_not_gt H)
      norm_num [L,E] at hLpos)
  have hYQ : Y<Q := by
    have H := (Nat.floor_le (Real.sqrt_nonneg L) : (Y:ℝ)≤Real.sqrt L)
    have H' : Real.sqrt L≤L := (Real.sqrt_le_iff.mpr ⟨hLpos.le,by nlinarith only [h4,mul_nonneg hLpos.le (show 0≤L-1 by linarith)]⟩)
    have HE : (Y:ℝ)<(Q:ℝ) := H.trans_lt (H'.trans_lt (by
      have HP := Real.log_le_sub_one_of_pos hQp
      change L≤_ at HP
      linarith only [HP]))
    exact_mod_cast HE
  obtain ⟨hYp,hY,hYlo,hYhi,⟨N,hN,hCap,htail⟩,hfirst⟩:=pratt_attach_multiplier_bands L b h4 hb hU
  have hV : Real.log 2≤Real.sqrt L := by
    have hLog₂ : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    exact hLog₂.trans ((Real.le_sqrt zero_le_one hLpos.le).mpr (by norm_num; exact (by linarith only [h4])))
  obtain ⟨M,hM,hMcover⟩:=pratt_multiplier_finite_cap (Real.sqrt L) hV
  let T := Finset.range (N+1)
  let J := (Finset.range ⌊12*U⌋₊).image (fun j=>j+1)
  have hJ (j : ℕ) (hj : j∈J) : 1≤j ∧ (j:ℝ)≤12*U := by
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
    have HF := Nat.floor_le (show 0≤12*U by linarith)
    exact ⟨by omega,(show ((i+1:ℕ):ℝ)≤(⌊12*U⌋₊:ℕ) by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)).trans HF⟩
  have hJcard : (J.card:ℝ)≤13*U := by
    have hh := (Finset.card_image_le (s:=Finset.range ⌊12*U⌋₊) (f:=fun j=>j+1))
    rw [Finset.card_range] at hh
    have H := (show (J.card:ℝ)≤(⌊12*U⌋₊:ℕ) by exact_mod_cast hh).trans (Nat.floor_le (show 0≤12*U by linarith))
    linarith only [H,hU₁]
  have hTJ : ∀ j∈J,1≤j ∧ ((j+1:ℕ):ℝ)≤13*U := by
    intro j hj
    exact ⟨(hJ j hj).1,by push_cast; linarith only [(hJ j hj).2,hU₁]⟩
  let R (j : ℕ) := (4*b)*U*(128*prattTVConstant 1)^4*((2*prattTVConstant 1)^4)^j
  have hRupper (j : ℕ) : 2*R j≤F*E^j*Real.log (Y:ℝ) := by
    have hb₄ : 0≤(128*prattTVConstant 1)^4 := by positivity
    have hE₄ : 0≤((2*prattTVConstant 1)^4)^j := by positivity
    have HF := mul_le_mul_of_nonneg_left hYlo (show 0≤(32*b*(128*prattTVConstant 1)^4)*((2*prattTVConstant 1)^4)^j by positivity)
    calc
      _ ≤ (32*b*(128*prattTVConstant 1)^4)*((2*prattTVConstant 1)^4)^j*Real.log (Y:ℝ) := by unfold R; nlinarith only [HF]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _)
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) j) hE₄ (le_trans zero_le_one (le_max_left _ _))) (by linarith only [hYlo,hU₁])
  have hScale : Tendsto prattScale atTop atTop := by
    unfold prattScale
    exact (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).atTop_mul_const hℓ
  have hCutExist (j : ℕ) : ∃ i,R j≤prattScale i :=
    ((hScale.eventually (eventually_ge_atTop (R j)))).exists
  let cut (j : ℕ) := Nat.find (hCutExist j)
  let Idrop (j : ℕ) := (Finset.range (M+1)).filter (fun i=>cut j≤ i)
  let Ismall (j : ℕ) := (Finset.range (M+1)).filter (fun i=>
    12≤ i ∧ Real.log (Y:ℝ)≤prattScale i ∧ prattScale i≤(F*E^j)*Real.log (Y:ℝ))
  let X (j x : ℕ) := (S x).filter (fun w=>w.length=j+1)
  let P (j : ℕ) (w : List ℕ) := Real.log (w.headD 0:ℝ)<2*R j
  let SL (j x : ℕ) := (X j x).filter (P j)
  let SD (j x : ℕ) := (X j x).filter (fun w=>¬P j w)
  have hRoot (x : ℕ) (hx : x<Q) : Q<q x ∧ q x≤2*Q := by unfold q; omega
  have hMw (x : ℕ) (hx : x<Q) (w : List ℕ) (hw : w∈S x) :
      ∃ m v, w=m::v ∧ 2≤m ∧ L^b<(m:ℝ) ∧ Real.log (m:ℝ)≤Real.sqrt L ∧ v≠[] ∧
        prattEarlyWord b h (m*q x+1) v ∧ (v.length:ℝ)≤12*U ∧
        Real.log ((m*q x+1:ℕ):ℝ)≤2*L ∧
        (∀ i≤v.length, readPrimePath (m*q x+1) (v.take i)≤Q*Q) ∧
        ∀ a∈v, 2≤a ∧ Real.log (a:ℝ)≤4*b*U := by
    obtain ⟨hq,m,v,rfl,hm,hbig,hmL,hv,he⟩:=hS x hx w hw
    let r := m*q x+1
    have hr : r.Prime := he.2 0 (by omega)
    have hqlog := Real.log_le_log hQp (show (Q:ℝ)≤q x by exact_mod_cast (hRoot x hx).1.le)
    have hbig' := (Real.rpow_le_rpow hLpos.le hqlog hb₀).trans_lt hbig
    have hqr : q x≤r := by
      unfold r
      exact (Nat.le_mul_of_pos_left _ (by omega : 0<m)).trans (Nat.le_add_right _ _)
    have hrl : 1≤Real.log (r:ℝ) :=
      (show (1:ℝ)≤L by linarith only [h4]).trans (hqlog.trans (Real.log_le_log
        (by exact_mod_cast hq.pos) (by exact_mod_cast hqr)))
    obtain ⟨HR,HL,HP,HM⟩:=HW Q (q x) m (h r) hL₂ (hRoot x hx).1 (hRoot x hx).2
      hm hmL hr (hh r hrl) v he.1 he.2
    have hvTiny : prattTinyWord b r v := by rcases he.1 with H|⟨j,_,H⟩; exact H.1; exact H.1
    exact ⟨m,v,rfl,hm,hbig',hmL,hv,he,HL,HR,HP,fun a ha=>⟨pratt_tiny_word_multipliers _ _ _ hvTiny a ha,HM a ha⟩⟩
  have hPath (x : ℕ) (hx : x<Q) {m : ℕ} {v : List ℕ}
      (ha : ∀ a∈v,2≤a ∧ Real.log (a:ℝ)≤4*b*U) (he : prattEarlyWord b h (m*q x+1) v)
      (B : Finset ℕ) (hm : m∈B) (j : ℕ) (hLen : v.length=j) :
      m::v∈prattSpecialPathWordSet B (T.biUnion (fun i=>if i≤N then prattMultiplierIndex i else ∅)) Nat.Prime j (q x) := by
    unfold prattSpecialPathWordSet
    apply Finset.mem_biUnion.mpr
    refine ⟨m,Finset.mem_filter.mpr ⟨hm,he.2 0 (by omega)⟩,Finset.mem_image.mpr ⟨v,?_,rfl⟩⟩
    rw [←hLen]
    apply pratt_prime_prefix_words_mem _ _ v (fun a ha'=>htail a (ha a ha').1 (ha a ha').2) he.2
  have hIndex (m : ℕ) (hm : 2≤m) (hLog : Real.log (m:ℝ)≤Real.sqrt L) (hBig : L^b<(m:ℝ)) :
      ∃ i≤M,m∈prattMultiplierIndex i ∧ 12≤ i ∧ Real.log (Y:ℝ)≤prattScale i ∧
        prattScale i≤Real.log (m:ℝ) ∧ Real.log (m:ℝ)<2*prattScale i := by
    obtain ⟨i,hmI,hi₀,hiY,hi₁,hi₂⟩:=hfirst m hm (by
      have H := Real.log_lt_log (Real.rpow_pos_of_pos hLpos _) hBig
      rwa [Real.log_rpow hLpos] at H)
    have Hpow := (hi₁.trans hLog)
    obtain ⟨k,hk,hkI⟩:=hMcover m hm hLog
    have hik : i=k := by
      by_contra H
      have hDisj := pratt_multiplier_index_disjoint i k H
      exact (Finset.disjoint_left.mp hDisj) hmI hkI
    exact ⟨i,hik ▸ hk,hmI,hi₀,hiY,hi₁,hi₂⟩
  have hSmallPath : ∀ j∈J,∀ x<Q, SL j x⊆prattSpecialPathWordSet ((Ismall j).biUnion prattMultiplierIndex)
      (T.biUnion (fun i=>if i≤N then prattMultiplierIndex i else ∅)) Nat.Prime j (q x) := by
    intro j hj x hx w hw
    obtain ⟨hX,hP⟩:=Finset.mem_filter.mp hw
    obtain ⟨hSx,hLen⟩:=Finset.mem_filter.mp hX
    obtain ⟨m,v,rfl,hm,hB,hL,hv,he,hWlen,hR,hp,ha⟩:=hMw x hx w hSx
    obtain ⟨i,hi,hmI,hi₀,hiY,hi₁,_⟩:=hIndex m hm hL hB
    have hiF : prattScale i≤(F*E^j)*Real.log (Y:ℝ) := hi₁.trans (hP.le.trans (hRupper j))
    have Hmem : m∈(Ismall j).biUnion prattMultiplierIndex :=
      Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hi₀,hiY,hiF⟩,hmI⟩
    exact hPath x hx ha he _ Hmem j (by simpa using hLen)
  have hSmallSupport (j : ℕ) (hj : j∈J) (x : ℕ) (hx : x<Q) (w : List ℕ) (hw : w∈SL j x) :
      w.length=j+1 ∧ (∀ m∈w,2≤m) ∧
      ∀ i≤w.length,Q<readPrimePath (q x) (w.take i) ∧ readPrimePath (q x) (w.take i)≤Q*Q ∧
        (readPrimePath (q x) (w.take i)).Prime := by
    obtain ⟨hX,hP⟩:=Finset.mem_filter.mp hw
    obtain ⟨hSx,hLen⟩:=Finset.mem_filter.mp hX
    obtain ⟨m,v,rfl,hm,hB,hL,hv,he,hWlen,hR,hp,ha⟩:=hMw x hx w hSx
    have HQ : Q<q x := (hRoot x hx).1
    have hQ₂ : 2≤Q := by
      by_contra HF
      have HH : Q<2 := lt_of_not_ge HF
      have E : Q=0 ∨ Q=1 := by omega
      rcases E with E|E <;> norm_num [L,E] at hLpos
    refine ⟨hLen,fun a hau=>?_ ,fun i hi=>?_⟩
    · rcases List.mem_cons.mp hau with rfl|ha'
      · exact hm
      · exact (ha a ha').1
    · cases i with
      | zero =>
        have hQsq : 2*Q≤Q*Q := Nat.mul_le_mul_right Q hQ₂
        exact ⟨HQ,(hRoot x hx).2.trans hQsq,(hS x hx _ hSx).1⟩
      | succ i =>
        simp only [List.take_succ_cons,readPrimePath]
        have hii : i≤v.length := by simpa using hi
        have HR : q x≤m*q x+1 := (Nat.le_mul_of_pos_left _ (by omega : 0<m)).trans (Nat.le_add_right _ _)
        have HD := primePath_doubling (v.take i) (m*q x+1) (fun a ha'=> (ha a (List.mem_of_mem_take ha')).1)
        exact ⟨HQ.trans_le (HR.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans HD)),hp i hii,he.2 i hii⟩
  have hGroups (j : ℕ) (hj : j∈J) (x : ℕ) (hx : x<Q) (m : ℕ) :
      ∑ w∈(SL j x).filter (fun w=>w.head?=some m),prattAttachTrueWeight (q x) τ w≤2*L^(1/4-b:ℝ) := by
    by_cases HM : ((SL j x).filter (fun w=>w.head?=some m)).Nonempty
    · obtain ⟨w,hw⟩:=HM
      obtain ⟨hw,hHead⟩:=Finset.mem_filter.mp hw
      obtain ⟨hX,_⟩:=Finset.mem_filter.mp hw
      obtain ⟨hSx,_⟩:=Finset.mem_filter.mp hX
      obtain ⟨n,v,rfl,hm,hB,hL,hv,he,hWlen,hR,hp,ha⟩:=hMw x hx w hSx
      have E : n=m := by simpa using hHead
      subst n
      let r := m*q x+1
      have hr : r.Prime := he.2 0 (by omega)
      have hr₂ : 2<r := by
        have HQ := (hRoot x hx).1
        have HQ' : 0<Q := by exact_mod_cast hQp
        have HP := Nat.mul_le_mul hm (show 1≤q x by omega)
        dsimp [r]
        omega
      have HR : Q≤r := by
        have HH := (Nat.le_mul_of_pos_left (q x) (by omega : 0<m)).trans (Nat.le_add_right (m*q x) 1)
        exact (hRoot x hx).1.le.trans HH
      apply pratt_attach_group_actual b τ hb₀ (zero_le_one.trans hτ) L hLpos h (q x) m (by omega) hB hR (SL j x) ?_
        (HA r hr hr₂ (hL₀.trans (Real.log_le_log hQp (by exact_mod_cast HR))))
      intro w' hw' he'
      have hwS : w'∈S x := (Finset.mem_filter.mp (Finset.mem_filter.mp hw').1).1
      obtain ⟨m',v',rfl,_,_,_,_,hep,_,_,_,_⟩:=hMw x hx w' hwS
      have E' : m'=m := by simpa using he'
      subst m'
      exact hep
    · rw [Finset.not_nonempty_iff_eq_empty.mp HM,Finset.sum_empty]
      positivity
  have hGroupsO (j : ℕ) (hj : j∈J) (x : ℕ) (hx : x<Q) (m : Option ℕ) :
      ∑ w∈(SL j x).filter (fun w=>w.head?=m),prattAttachTrueWeight (q x) τ w≤2*L^(1/4-b:ℝ) := by
    cases m with
    | some m => exact hGroups j hj x hx m
    | none =>
      have E : (SL j x).filter (fun w=>w.head?=none)=∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        intro HH'
        obtain ⟨w,hw⟩:=HH'
        obtain ⟨HW,He⟩:=Finset.mem_filter.mp hw
        have HH := (hSmallSupport j hj x hx w HW).1
        cases w with
        | nil => simp at HH
        | cons a w => simp at He
      rw [E,Finset.sum_empty]
      positivity
  obtain ⟨Bad,hBad,HB'⟩:=HB Q N hL₁ Ismall T J SL hY hYp hYQ hCap
    (fun _ hi=>Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hJcard hTJ
    (fun j _ i hi=>(Finset.mem_filter.mp hi).2) hSmallPath hSmallSupport hGroupsO
  have hDropBound (x : ℕ) (hx : x<Q) (hqx : (q x).Prime) :
      ∑ j∈J,∑ w∈SD j x,prattAttachTrueWeight (q x) τ w≤1/128 := by
    apply le_trans _ (pratt_attach_scale_drop τ (zero_le_one.trans hτ) hτ₂ T J Idrop cut N (q x) hqx
      (fun _ hi=>Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (fun j hj=>(hJ j hj).1)
      (fun _ _ _ hi=>(Finset.mem_filter.mp hi).2) ?_)
    · apply Finset.sum_le_sum
      intro j hj
      have HS :
          SD j x ⊆ prattSpecialPathWordSet ((Idrop j).biUnion prattMultiplierIndex)
            (T.biUnion prattMultiplierIndex) Nat.Prime j (q x) := by
        intro w hw
        obtain ⟨hX,hP⟩:=Finset.mem_filter.mp hw
        obtain ⟨hSx,hLen⟩:=Finset.mem_filter.mp hX
        obtain ⟨m,v,rfl,hm,hB,hL,hv,he,hWlen,hR,hp,ha⟩:=hMw x hx w hSx
        obtain ⟨i,hi,hmI,hi₀,hiY,hi₁,hi₂⟩:=hIndex m hm hL hB
        have Hnot : 2*R j≤Real.log (m:ℝ) := le_of_not_gt hP
        have HI : cut j≤ i := by
          apply Nat.le_of_not_lt
          intro H
          exact (Nat.find_min (hCutExist j) H) (by linarith only [Hnot,hi₂])
        have Hmem : m∈(Idrop j).biUnion prattMultiplierIndex :=
          Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),HI⟩,hmI⟩
        have HT : (T.biUnion (fun i=>if i≤N then prattMultiplierIndex i else ∅)) = T.biUnion prattMultiplierIndex := by
          apply Finset.biUnion_congr rfl
          intro i hi
          rw [if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
        rw [←HT]
        exact hPath x hx ha he _ Hmem j (by simpa using hLen)
      rw [←pratt_attachment_index_mass_exact]
      have Hpos (w : List ℕ) : 0≤(w.map (fun m : ℕ=>τ/(m:ℝ))).prod := by
        induction w with
        | nil => simp
        | cons a w ih => simp only [List.map_cons,List.prod_cons]; positivity
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg HS (fun w _ _=>Hpos w))
      apply Finset.sum_le_sum
      intro w hw
      have hW := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
      obtain ⟨m,v,rfl,hm,_,_,_,_,_,_,_,ha⟩:=hMw x hx w hW
      apply (pratt_attach_true_weight_domination (q x) τ hτ _ _).2
      intro a hwa
      rcases List.mem_cons.mp hwa with rfl|H
      · exact hm
      · exact (ha a H).1
    · intro j hj
      have HC := Nat.find_spec (hCutExist j)
      change R j≤prattScale (cut j) at HC
      apply le_trans _ HC
      unfold R
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hN (by positivity)) (by positivity)
  refine ⟨Bad,hBad,fun x hx hqx hxB=>?_⟩
  have hF (w : List ℕ) (hw : w∈S x) : w.length-1∈J := by
    obtain ⟨m,v,rfl,_,_,_,hv,_,HL,_,_,_⟩:=hMw x hx w hw
    have HV : 0<v.length := Nat.pos_iff_ne_zero.mpr (fun E=>hv (List.length_eq_zero_iff.mp E))
    have HF : v.length≤⌊12*U⌋₊ := Nat.le_floor HL
    exact Finset.mem_image.mpr ⟨v.length-1,Finset.mem_range.mpr (by omega),by simp; omega⟩
  have Hsplit :
      (∑ w∈S x,prattAttachTrueWeight (q x) τ w) =
        (∑ j∈J,∑ w∈SL j x,prattAttachTrueWeight (q x) τ w) +
        (∑ j∈J,∑ w∈SD j x,prattAttachTrueWeight (q x) τ w) := by
    rw [←Finset.sum_fiberwise_of_maps_to hF,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have E : (S x).filter (fun w=>w.length-1=j) = X j x := by
      ext w
      have H := (hJ j hj).1
      simp only [X,Finset.mem_filter]
      constructor
      · intro ⟨hSx,hLen⟩
        exact ⟨hSx,by omega⟩
      · intro ⟨hSx,hLen⟩
        exact ⟨hSx,by omega⟩
    rw [E]
    exact (Finset.sum_filter_add_sum_filter_not (X j x) (P j) _).symm
  rw [Hsplit]
  have H₁ := HB' x hx hqx hxB
  have H₂ := hDropBound x hx hqx
  change (∑ j∈J,∑ w∈SL j x,prattAttachTrueWeight (q x) τ w)<1/128 at H₁
  linarith only [H₁,H₂]

#print axioms pratt_attach_small_actual
end
end Pratt
