import Suite.PrattResumeEarlyConcreteCodes
import Suite.PrattResumeEarlyTailClass

namespace Pratt
open Set Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 8000000

theorem pratt_early_weight_ratio_le_reciprocal (σ : ℝ) (hσ : 0≤σ)
    {q p : ℕ} (hq : q.Prime) (hqp : q≤p) :
    prattEarlyWeight σ p≤prattEarlyWeight σ q*((q:ℝ)/(p:ℝ)) := by
  have hQ : (0:ℝ)<q := by exact_mod_cast hq.pos
  have hP : (0:ℝ)<p := hQ.trans_le (by exact_mod_cast hqp)
  have hL : 0<Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hL' := Real.log_le_log hQ (by exact_mod_cast hqp : (q:ℝ)≤p)
  have hLL := Real.rpow_le_rpow hL.le hL' hσ
  have hLP := hL.trans_le hL'
  unfold prattEarlyWeight
  have H : (1/((q:ℝ)*Real.log (q:ℝ)^σ))*((q:ℝ)/(p:ℝ))=
      1/((p:ℝ)*Real.log (q:ℝ)^σ) := by
    field_simp [hQ.ne',hP.ne',(Real.rpow_pos_of_pos hL σ).ne'] <;> ring
  rw [H]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hLL hP.le)

theorem pratt_early_canonical_dyad_code (n N : ℕ) (hn : 2≤n) (hN : n<N) :
    ∃ i x : ℕ, i<N ∧ x<2^i ∧ n=(2:ℕ)^i+1+x := by
  let i := (n-1).log2
  let x := n-((2:ℕ)^i+1)
  have H := pratt_early_canonical_dyad_bounds n hn
  change 0<(2:ℕ)^i ∧ (2:ℕ)^i<n ∧ n≤2*(2:ℕ)^i at H
  have hI (i : ℕ) : i+1≤(2:ℕ)^i := by induction i with
    | zero => simp
    | succ i ih => rw [pow_succ]; omega
  exact ⟨i,x,by have := hI i; omega,by dsimp [x]; omega,by dsimp [x]; omega⟩

private theorem code_retained_root_window
    (M x a b : ℕ) (hw : 1000000≤Real.log (M:ℝ)) (hx : x<M)
    (ha : 0<a) (hb : b≤1) (hA : Real.log (a:ℝ)≤
      3*(Real.log (M:ℝ))^(4/3:ℝ)-2*Real.log (M:ℝ)) :
    let w := Real.log (M:ℝ)
    w≤Real.log (a*(M+1+x)+b:ℕ) ∧ Real.log (a*(M+1+x)+b:ℕ)≤3*w^(4/3:ℝ) := by
  dsimp only
  let w := Real.log (M:ℝ)
  have hM1 : 1<(M:ℝ) := (Real.log_pos_iff (by positivity)).mp (by linarith only [hw])
  have hM0 := zero_lt_one.trans hM1
  have ha0 : (0:ℝ)<a := by exact_mod_cast ha
  have hMnat : 3≤M := by
    by_contra H
    have hB := Real.log_le_log hM0 (by exact_mod_cast (show M≤2 by omega) : (M:ℝ)≤2)
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
    linarith only [hB,h2,hw]
  have hComp : M≤a*(M+1+x)+b := by
    have H := Nat.mul_le_mul_right (M+1+x) (show 1≤a by omega)
    simp only [one_mul] at H
    omega
  refine ⟨Real.log_le_log hM0 (by exact_mod_cast hComp),?_⟩
  have hNat : a*(M+1+x)+b≤a*M^2 := by
    have hM' : M+1+x+1≤M^2 := by
      have hm := Nat.mul_le_mul_right M hMnat
      nlinarith only [hm,hx,hMnat]
    have H := Nat.mul_le_mul_left a hM'
    rw [Nat.mul_add, Nat.mul_one] at H
    omega
  have hR0 : (0:ℝ)<(a*(M+1+x)+b:ℕ) := by exact_mod_cast (show 0<a*(M+1+x)+b by positivity)
  have H := Real.log_le_log hR0 (by exact_mod_cast hNat :
    ((a*(M+1+x)+b:ℕ):ℝ)≤(a:ℝ)*(M:ℝ)^2)
  rw [Real.log_mul ha0.ne' (by positivity),Real.log_pow] at H
  push_cast at H ⊢
  linarith only [hA,H]

private theorem pratt_early_dyad_root_geometry (i x : ℕ) (hx : x<(2:ℕ)^i) :
    let w := prattEarlyDyadLog i
    w≤Real.log ((2:ℕ)^i+1+x:ℕ) ∧ Real.log ((2:ℕ)^i+1+x:ℕ)≤4*(1+w)^(4/3:ℝ) := by
  let M := (2:ℕ)^i
  let w := prattEarlyDyadLog i
  have hM0 : (0:ℝ)<M := by positivity
  have hw : 0≤w := Real.log_natCast_nonneg M
  have hu : (M+1+x:ℕ)≤2*M := by omega
  have hLo : w≤Real.log (M+1+x:ℕ) := Real.log_le_log hM0
    (by exact_mod_cast (show M≤M+1+x by omega))
  have hHi := Real.log_le_log (show (0:ℝ)<(M+1+x:ℕ) by positivity)
    (by exact_mod_cast hu : ((M+1+x:ℕ):ℝ)≤2*(M:ℝ))
  rw [Real.log_mul (by norm_num) hM0.ne'] at hHi
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hU : 1+w≤(1+w)^(4/3:ℝ) := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
      (by linarith only [hw] : 1≤1+w) (by norm_num : (1:ℝ)≤4/3))
  change _ ∧ _
  have H : Real.log (M+1+x:ℕ)≤4*(1+w)^(4/3:ℝ) := by
    change Real.log (M+1+x:ℕ)≤Real.log 2+w at hHi
    linarith only [hHi,h₂,hU,hw]
  exact ⟨hLo,H⟩

private theorem pratt_early_dyad_root_smallwindow (i x : ℕ) (hx : x<(2:ℕ)^i)
    (hw : 1000000≤prattEarlyDyadLog i) :
    Real.log ((2:ℕ)^i+1+x:ℕ)≤3*(prattEarlyDyadLog i)^(4/3:ℝ) := by
  let M := (2:ℕ)^i
  let w := prattEarlyDyadLog i
  have hM0 : (0:ℝ)<M := by positivity
  have hu : (M+1+x:ℕ)≤2*M := by omega
  have hHi := Real.log_le_log (show (0:ℝ)<(M+1+x:ℕ) by positivity)
    (by exact_mod_cast hu : ((M+1+x:ℕ):ℝ)≤2*(M:ℝ))
  rw [Real.log_mul (by norm_num) hM0.ne'] at hHi
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hw' : 1000000≤w := hw
  have hU : w≤w^(4/3:ℝ) := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
      (by linarith only [hw'] : 1≤w) (by norm_num : (1:ℝ)≤4/3))
  change Real.log (M+1+x:ℕ)≤Real.log 2+w at hHi
  change Real.log (M+1+x:ℕ)≤3*w^(4/3:ℝ)
  linarith only [hHi,h₂,hU,hw']

/-- All actual backward paths are covered by the explicit six code families.
The long-link code is used only with a proved prefix in the literal f_z.
The bad-source code is selected by a genuine position in the short suffix. -/
theorem pratt_early_concrete_code_cover
    (Good : ℕ→Prop) (z σ B : ℝ) (hz : 0≤z) (hz1 : z≤1) (hσ : 0≤σ)
    (hB : 1000000≤B) (I N : ℕ) (hI : ∀ i<I,prattEarlyDyadLog i<B)
    (t : (Σ _ : ℕ,List ℕ)) (ht : t∈prattEarlyTruncatedWords N) :
    let K := 136+32*(4*(1+B)^(4/3:ℝ)+B)
    ∃ c∈prattEarlyCodes Good K I N,prattEarlyCodeDecode c=t ∧
        prattEarlyWeight σ t.1*z^t.2.length≤prattEarlyCodePay z σ c := by
  rcases t with ⟨p,b⟩
  simp only [prattEarlyTruncatedWords,Finset.mem_sigma,Finset.mem_filter,Finset.mem_range] at ht
  obtain ⟨⟨hpN,hp⟩,hb⟩ := ht
  let K := 136+32*(4*(1+B)^(4/3:ℝ)+B)
  have hWt : 0≤prattEarlyWeight σ p :=
    div_nonneg (by norm_num) (mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_natCast_nonneg _) _))
  have hDiscard (hd : Real.log (p:ℝ)≤K*(1+(b.length:ℝ))^44) :
      ∃ c∈prattEarlyCodes Good K I N,prattEarlyCodeDecode c=⟨p,b⟩ ∧
        prattEarlyWeight σ p*z^b.length≤prattEarlyCodePay z σ c := by
    refine ⟨.inl ⟨p,b⟩,?_,rfl,le_rfl⟩
    simp only [prattEarlyCodes,Finset.inl_mem_disjSum,Finset.inr_mem_disjSum,Finset.mem_filter,prattEarlyTruncatedWords,
      Finset.mem_sigma,Finset.mem_range]
    exact ⟨⟨⟨hpN,hp⟩,hb⟩,hd⟩
  obtain ⟨q,u,hq,hU,hTrace⟩ := pratt_early_finite_words_backtrace_witness p p hp b hb
  have hqN : q<N := by
    have H := pratt_early_actual_word_length_le_terminal hU
    omega
  have hMark (s : ℕ) (a v : List ℕ)
      (he : u=a++v) (hA : PrattEarlyActualWord q s a) (hS : s.Prime) (hBad : ¬Good s)
      (hBig : 1000000≤Real.log (s:ℝ)) (hv : 0<v.length)
      (hVL : (v.length:ℝ)≤(Real.log (s:ℝ))^(1/32:ℝ))
      (hV : PrattEarlyShortWord s p v) :
      ∃ c∈prattEarlyCodes Good K I N,prattEarlyCodeDecode c=⟨p,b⟩ ∧
        prattEarlyWeight σ p*z^b.length≤prattEarlyCodePay z σ c := by
    have hsN : s<N := by
      have H := pratt_early_actual_word_length_le_terminal (pratt_early_short_to_actual hV)
      omega
    obtain ⟨i,x,hi,hx,hsx⟩ := pratt_early_canonical_dyad_code s N hS.two_le hsN
    have hspan : (2:ℕ)^i<s ∧ s≤2*(2:ℕ)^i := by omega
    obtain ⟨hA',hP',hTrace',hLen⟩ := pratt_early_actual_word_split_decode hA hS
      (pratt_early_short_to_actual hV) (by rw [←he,hTrace])
    refine ⟨.inr (.inr (.inr (.inl ⟨i,s,prattEarlyBacktrace q a,v.length,v⟩))),
      ?_,?_,?_⟩
    · simp only [prattEarlyCodes,Finset.inl_mem_disjSum,Finset.inr_mem_disjSum,Finset.mem_sigma,Finset.mem_filter,
        Finset.mem_range,Finset.mem_Ioc,Finset.mem_Icc]
      exact ⟨hi,⟨hspan,hS,hBad⟩,hA',⟨hv,(Nat.le_floor_iff (by positivity)).mpr hVL⟩,
        pratt_early_exceptional_suffix_mem s p hV hS hBig hVL⟩
    · simp only [prattEarlyCodeDecode,hP',hTrace']
    · simp only [prattEarlyCodePay,hP',hLen,pow_add]
      have HT := mul_le_mul_of_nonneg_left (pow_le_one₀ hz hz1 (n:=v.length))
        (pow_nonneg hz (prattEarlyBacktrace q a).length)
      rw [mul_one] at HT
      exact mul_le_mul_of_nonneg_left HT hWt
  rcases pratt_early_word_last_long hU with hShort | ⟨s,m,a,v,hSplit,hA,hS,hR,hm,hLong,hV⟩
  · cases hu : u with
    | nil =>
      have he : q=p := by simpa only [hu,readPrimePath] using pratt_early_actual_word_read hU
      have hb0 : b=[] := by simpa only [hu,prattEarlyBacktrace] using hTrace.symm
      obtain ⟨i,x,hi,hx,hqX⟩ := pratt_early_canonical_dyad_code q N hq.two_le hqN
      refine ⟨.inr (.inl ⟨i,q⟩),?_,?_,?_⟩
      · simp only [prattEarlyCodes,Finset.inl_mem_disjSum,Finset.inr_mem_disjSum,Finset.mem_sigma,Finset.mem_range,
          prattSparsePrimeDyad,Finset.mem_filter,Finset.mem_Ioc]
        exact ⟨hi,⟨by omega,by omega⟩,hq⟩
      · simp [prattEarlyCodeDecode,he,hb0]
      · simp [prattEarlyCodePay,he,hb0]
    | cons n l =>
      obtain ⟨i,x,hi,hx,hqX⟩ := pratt_early_canonical_dyad_code q N hq.two_le hqN
      let w := prattEarlyDyadLog i
      have hRgeo := pratt_early_dyad_root_geometry i x hx
      rw [←hqX] at hRgeo
      have hw : 0≤w := Real.log_natCast_nonneg ((2:ℕ)^i)
      rcases pratt_early_terminal_short_classify Good B w hB hw
          (PrattEarlyActualWord.empty q) hq hShort hRgeo.1 hRgeo.2 with
        hD|⟨s,a,v,hEq,hA,hS,hBad,hBig,hv,hVL,hV⟩|⟨hW,hLen,hRet⟩
      · apply hDiscard
        simpa only [List.nil_append,←hTrace,pratt_early_backtrace_length] using hD
      · exact hMark s a v (by simpa only [List.nil_append] using hEq) hA hS hBad hBig hv hVL hV
      · have huPos : 0<u.length := by simp [hu]
        have hBig := hB.trans hW
        have hRoot : (1*((2:ℕ)^i+1+x)+0).Prime := by simpa only [one_mul,add_zero,←hqX] using hq
        have hR' : PrattEarlyRetainedWord Good (1*((2:ℕ)^i+1+x)+0) p u := by
          simpa only [one_mul,add_zero,←hqX] using hRet
        have hLow : w≤Real.log (1*((2:ℕ)^i+1+x)+0:ℕ) := by simpa only [one_mul,add_zero,←hqX] using hRgeo.1
        have hHigh : Real.log (1*((2:ℕ)^i+1+x)+0:ℕ)≤3*w^(4/3:ℝ) := by
          simpa only [one_mul,add_zero] using pratt_early_dyad_root_smallwindow i x hx hBig
        have hFam := pratt_early_retained_family_mem_of_actual Good ((2:ℕ)^i) 1 0 u.length x w
          hBig hR' hRoot hLow hHigh rfl hLen
        have hp' := pratt_early_actual_word_read hU
        refine ⟨.inr (.inr (.inl ⟨i,u.length,x,u⟩)),?_,?_,?_⟩
        · simp only [prattEarlyCodes,Finset.inl_mem_disjSum,Finset.inr_mem_disjSum,Finset.mem_sigma,Finset.mem_filter,
            Finset.mem_range,Finset.mem_Icc,prattEarlyAffinePrimeRoots]
          exact ⟨hi,⟨huPos,(Nat.le_floor_iff (by positivity)).mpr hLen⟩,⟨hx,hRoot⟩,hFam⟩
        · simp only [prattEarlyCodeDecode,←hqX,hp',hTrace]
        · simp only [prattEarlyCodePay,←hqX,hp']
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ hz hz1) hWt
  · have hL0 : 0<Real.log (s:ℝ) := Real.log_pos (by exact_mod_cast hS.one_lt)
    have hm2 : 2≤m := by
      by_contra! H
      have hm1 : m=1 := le_antisymm (Nat.le_of_lt_succ H) hm
      have ht := Real.rpow_pos_of_pos hL0 (3/4:ℝ)
      simp [hm1] at hLong
      exact (not_le_of_gt ht) hLong
    have hS' : s<N := by
      have H := pratt_early_actual_word_length_le_terminal (pratt_early_short_to_actual hV)
      have HS := Nat.le_mul_of_pos_left s hm
      omega
    have hmN : m<N := by
      have H := pratt_early_actual_word_length_le_terminal (pratt_early_short_to_actual hV)
      have HM := Nat.le_mul_of_pos_right m hS.pos
      omega
    have hAS : PrattEarlyActualWord q (m*s+1) (a++[m]) := pratt_early_actual_word_append hA
      (PrattEarlyActualWord.cons hS hR hm (PrattEarlyActualWord.empty _))
    have hSplit' : u=(a++[m])++v := by simpa only [List.append_assoc,List.singleton_append] using hSplit
    have hTr (v' : List ℕ) : prattEarlyBacktrace q ((a++[m])++v')=
        prattEarlyBacktrace (m*s+1) v'++s::prattEarlyBacktrace q a := by
      rw [pratt_early_backtrace_append,pratt_early_actual_word_read hAS,
        pratt_early_backtrace_append,pratt_early_actual_word_read hA]
      simp [prattEarlyBacktrace]
    have hBack : b=prattEarlyBacktrace (m*s+1) v++s::prattEarlyBacktrace q a := by
      rw [←hTrace,hSplit',hTr]
    have hPreMem := pratt_early_backtrace_mem hA hS s
      (by have := pratt_early_actual_word_length_le_terminal hA; omega)
    have hP' := pratt_early_actual_word_read (pratt_early_short_to_actual hV)
    by_cases hv0 : v=[]
    · have hPS : m*s+1=p := by simpa only [hv0,readPrimePath] using hP'
      have hBE : b=s::prattEarlyBacktrace q a := by simpa [hv0,prattEarlyBacktrace] using hBack
      refine ⟨.inr (.inr (.inr (.inr (.inl ⟨s,prattEarlyBacktrace q a,m⟩)))),
        ?_,?_,?_⟩
      · simp only [prattEarlyCodes,Finset.inl_mem_disjSum,Finset.inr_mem_disjSum,Finset.mem_sigma,
          Finset.mem_filter,Finset.mem_range]
        exact ⟨⟨hS',hS⟩,hPreMem,hmN,hR,hLong⟩
      · simp only [prattEarlyCodeDecode,hPS,hBE]
      · simp only [prattEarlyCodePay,hPS,hBE,List.length_cons,pow_succ,mul_assoc,le_refl]
    · obtain ⟨i,x,hi,hx,hmX⟩ := pratt_early_canonical_dyad_code m N hm2 hmN
      let M := (2:ℕ)^i
      let w := prattEarlyDyadLog i
      have hM0 : 0<M := by positivity
      have hL : M<m := by dsimp [M]; omega
      have hT : m≤2*M := by dsimp [M]; omega
      obtain ⟨hLo,hHi⟩ := pratt_early_long_initial_geometry M s m hM0 hS hL hT hLong
      have hw : 0≤w := Real.log_natCast_nonneg M
      rcases pratt_early_terminal_short_classify Good B w hB hw hAS hR hV hLo hHi with
        hD|⟨r,c,d,hE,hC,hP,hNo,hBig,hPos,hLen,hD⟩|⟨hW,hLen,hRet⟩
      · apply hDiscard
        simpa only [←hSplit',←hTrace,pratt_early_backtrace_length] using hD
      · exact hMark r c d (hSplit'.trans hE) hC hP hNo hBig hPos hLen hD
      · have hBig := hB.trans hW
        have hIG : I ≤ i := Nat.le_of_not_gt (fun H=> (not_le_of_gt (hI _ H)) hW)
        have hGeo := pratt_early_long_link_multiplier_window M s m hBig hL hT hLong
        change Real.log (s:ℝ)≤3*w^(4/3:ℝ)-2*w at hGeo
        have hsUp : Real.log (s*(M+1+x)+1:ℕ)≤3*w^(4/3:ℝ) := by
          exact (code_retained_root_window M x s 1 hBig hx hS.pos (by decide) hGeo).2
        have hMul : s*(M+1+x)+1=m*s+1 := by
          change s*((2:ℕ)^i+1+x)+1=_
          rw [←hmX,mul_comm s m]
        have hRet' : PrattEarlyRetainedWord Good (s*(M+1+x)+1) p v := by
          simpa only [hMul] using hRet
        have hR' : (s*(M+1+x)+1).Prime := by simpa only [hMul] using hR
        have hLo' : w≤Real.log (s*(M+1+x)+1:ℕ) := by simpa only [hMul] using hLo
        have hFam := pratt_early_retained_family_mem_of_actual Good M s 1 v.length x w hBig
          hRet' hR' hLo' hsUp rfl hLen
        refine ⟨.inr (.inr (.inr (.inr (.inr ⟨s,prattEarlyBacktrace q a,i,v.length,x,v⟩)))),
          ?_,?_,?_⟩
        · simp only [prattEarlyCodes,Finset.inl_mem_disjSum,Finset.inr_mem_disjSum,Finset.mem_sigma,Finset.mem_filter,
            Finset.mem_range,Finset.mem_Icc,prattEarlyAffinePrimeRoots]
          exact ⟨⟨hS',hS⟩,hPreMem,⟨hi,hIG,hGeo⟩,
            ⟨List.length_pos_iff.mpr hv0,(Nat.le_floor_iff (by positivity)).mpr hLen⟩,⟨hx,hR'⟩,hFam⟩
        · simp only [prattEarlyCodeDecode,←hmX,hP',hBack]
        · have hSP : s≤p := by
            have HA := pratt_early_actual_word_length_le_terminal (pratt_early_short_to_actual hV)
            have HB := Nat.le_mul_of_pos_left s hm
            omega
          have hLEN : b.length=(prattEarlyBacktrace q a).length+1+v.length := by
            rw [hBack,List.length_append,List.length_cons,pratt_early_backtrace_length (m*s+1) v]
            omega
          simp only [prattEarlyCodePay,←hmX,hP',hLEN,pow_add,pow_one]
          have hReward := mul_le_mul_of_nonneg_left (pow_le_one₀ hz hz1 (n:=v.length))
            (show 0≤z^(prattEarlyBacktrace q a).length*z from mul_nonneg (pow_nonneg hz _) hz)
          refine (mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hReward) hWt).trans ?_
          have H := mul_le_mul_of_nonneg_right (pratt_early_weight_ratio_le_reciprocal σ hσ hS hSP)
            (show 0≤z^(prattEarlyBacktrace q a).length*z from mul_nonneg (pow_nonneg hz _) hz)
          exact H.trans_eq (by ring)

#print axioms pratt_early_concrete_code_cover
end
end Pratt
