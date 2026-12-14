import Suite.PrattResumeTinyEarlySharpWindows
import Suite.PrattResumeAttachHugeWindows
import Suite.PrattResumeTinySplit

namespace Pratt
open Filter
noncomputable section
set_option maxHeartbeats 2200000
theorem pratt_attach_small_first_windows (b : ℝ) (hb : 0≤b) :
    ∃ L₀ : ℝ, ∀ Q q m h : ℕ, L₀≤Real.log (Q:ℝ) → Q<q → q≤2*Q →
      2≤m → Real.log (m:ℝ)≤Real.sqrt (Real.log (Q:ℝ)) → let r := m*q+1
      r.Prime → (h:ℝ)≤Real.log (Real.log (r:ℝ)) →
      ∀ w, (prattTinyBefore b r w ∨ prattTinyAfterEarly b r h w) →
      (∀ i ≤ w.length,(readPrimePath r (w.take i)).Prime) →
      let L := Real.log (Q:ℝ)
      let U := Real.log L
      Real.log (r:ℝ)≤2*L ∧ (w.length:ℝ)≤12*U ∧
      (∀ i ≤ w.length,readPrimePath r (w.take i)≤Q*Q) ∧
      ∀ a∈w,Real.log (a:ℝ)≤4*b*U := by
  obtain ⟨U₀,H⟩:=pratt_tiny_early_sharp_windows b hb
  let C := 48*(2*b+1)
  have hC : 0<C := by unfold C; positivity
  have HH := (isLittleO_log_rpow_rpow_atTop (s:=1) 2 (by norm_num)).bound (one_div_pos.mpr hC)
  obtain ⟨L₁,HL₁⟩:=eventually_atTop.mp HH
  let L₀ := max (max U₀ L₁) (max 64 (Real.exp 5))
  refine ⟨L₀,fun Q q m h hL hQq hq hM hm=>?_⟩
  dsimp only
  intro hr hh w hw hp
  let r := m*q+1
  let L := Real.log (Q:ℝ)
  let U := Real.log L
  have hL64 : 64≤L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLp : 0<L := by linarith
  have hLexp : Real.exp 5≤L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hU : 5≤U := by unfold U; rw [←Real.log_exp 5]; exact Real.log_le_log (Real.exp_pos _) hLexp
  have hQp : 0<(Q:ℝ) := by exact_mod_cast (show 0<Q by by_contra! H; norm_num [Nat.eq_zero_of_le_zero H,L] at hLp)
  have hqpos : 0<q := hQq.pos
  have hqp : 0<(q:ℝ) := by exact_mod_cast hqpos
  have hmp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hqr : q≤r := by
    have HH := Nat.mul_le_mul_right q (show 1≤m by omega)
    unfold r
    omega
  have hr₂ : 2<r := by
    have H := Nat.mul_le_mul hM (show 1≤q by omega)
    unfold r
    omega
  have hℓ₂ : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hQq' := Real.log_le_log hQp (show (Q:ℝ)≤q by exact_mod_cast hQq.le)
  have hU₀ : U₀≤Real.log (r:ℝ) :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (hL.trans
      (hQq'.trans (Real.log_le_log hqp (by exact_mod_cast hqr)))))
  have hrL : Real.log (r:ℝ)≤(3/2)*L := by
    have HF : r≤2*m*q := by
      have H : 0<m*q := Nat.mul_pos (by omega) hqpos
      unfold r
      rw [show 2*m*q=2*(m*q) by ring]
      omega
    have HR := Real.log_le_log (show 0<(r:ℝ) by exact_mod_cast hr.pos)
      (show (r:ℝ)≤2*(m:ℝ)*(q:ℝ) by exact_mod_cast HF)
    rw [Real.log_mul (by positivity) hqp.ne',Real.log_mul (by norm_num) hmp.ne'] at HR
    have HQ := Real.log_le_log hqp (show (q:ℝ)≤2*(Q:ℝ) by exact_mod_cast hq)
    rw [Real.log_mul (by norm_num) hQp.ne'] at HQ
    have HS : Real.sqrt L≤L/4 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith,by nlinarith only [mul_nonneg hLp.le (show 0≤L-16 by linarith)]⟩
    change Real.log (m:ℝ)≤Real.sqrt L at hm
    change _≤Real.log 2+L at HQ
    linarith only [HR,HQ,HS,hm,hℓ₂,hL64]
  have hRlog : 0<Real.log (r:ℝ) := Real.log_pos (by exact_mod_cast hr.one_lt)
  have hrL' : Real.log (r:ℝ)≤2*L := hrL.trans (by linarith)
  have hLog := Real.log_le_log hRlog hrL'
  rw [Real.log_mul (by norm_num) hLp.ne'] at hLog
  have hUL : Real.log (Real.log (r:ℝ))≤U+1 := by change _≤Real.log 2+U at hLog; linarith only [hLog,hℓ₂]
  obtain ⟨Hlen,_,HM⟩:=H r h hr hr₂ hU₀ hh w hw hp
  have hlen : (w.length:ℝ)≤12*U := by linarith only [Hlen,hUL,hU]
  let d := b*Real.log (2*L)+1
  have hD : 0≤d := by
    have HD : 0≤Real.log (2*L) := Real.log_nonneg (by linarith)
    unfold d
    positivity
  have hD' : d≤(2*b+1)*U := by
    have HE : Real.log (2*L)≤2*U := by
      rw [Real.log_mul (by norm_num) hLp.ne']
      change Real.log 2+U≤2*U
      linarith only [hℓ₂,hU]
    unfold d
    nlinarith only [mul_le_mul_of_nonneg_left HE hb,hU]
  have hQuad : U^2≤L/C := by
    have HX := HL₁ L ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
    rw [show (Real.log L)^(2:ℝ)=(Real.log L)^2 from Real.rpow_natCast _ 2,Real.rpow_one,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg hLp.le] at HX
    convert HX using 1 <;> ring
  have hInc : (w.length:ℝ)*d≤L/4 := by
    have HE := mul_le_mul_of_nonneg_right hlen hD
    have HE' := mul_le_mul_of_nonneg_left hD' (show 0≤12*U by linarith)
    have HE'' := (le_div_iff₀ hC).mp hQuad
    change U^2*(48*(2*b+1))≤L at HE''
    calc
      _ ≤ 12*U*d := HE
      _ ≤ 12*U*((2*b+1)*U) := HE'
      _ ≤ L/4 := by linarith only [HE'']
  have hwTiny : prattTinyWord b r w := by rcases hw with H|⟨j,_,H⟩; exact H.1; exact H.1
  refine ⟨hrL',hlen,?_,?_⟩
  · intro i hi
    have Henv := pratt_tiny_prefix_log_envelope b L d r w hb hLp hD hr.one_lt le_rfl
      (by exact (add_le_add hrL hInc).trans (by linarith only [hLp])) hwTiny i
    have HP : Real.log (readPrimePath r (w.take i):ℝ)≤2*L :=
      Henv.trans ((add_le_add hrL hInc).trans (by linarith only [hLp]))
    have HE := Real.exp_le_exp.mpr HP
    rw [Real.exp_log (by exact_mod_cast (hp i hi).pos),show 2*L=L+L by ring,Real.exp_add,
      show Real.exp L=(Q:ℝ) from Real.exp_log hQp] at HE
    exact_mod_cast HE
  · intro a ha
    have HH := HM a ha
    have HE := mul_le_mul_of_nonneg_left (show Real.log (Real.log (r:ℝ))≤2*U by linarith only [hU,hUL]) (show 0≤2*b by positivity)
    nlinarith only [HH,HE]

#print axioms pratt_attach_small_first_windows
end
end Pratt
