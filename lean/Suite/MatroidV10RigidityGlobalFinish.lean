import Suite.MatroidV10RigidityGlobalArithmetic

namespace MatroidBounds
set_option maxHeartbeats 0

/-- Unnormalized geometric counts and closure law yield an explicit
    k−1+1/(2k)+5/k² terminal coefficient. -/
theorem rigidity_finish_unnormalized
    (k X n N V τ P T good small nsmall j p missing excess nonsimple closure : ℝ)
    (hk : 4≤k) (hX : 0<X) (hτ : k-1<τ)
    (hN : n≤N) (hNX : n≤k*X) (hV : 0≤V)
    (hP : 0≤P ∧ P≤X) (hT : 0≤T) (hCl : 0≤closure)
    (hGap : (k-1+1/k-τ)*X=(k-1)/k^2*(k*X-n+V)+closure)
    (hCharge : (τ-(k-1))*P+T≤2*closure)
    (hEx : 0≤excess) (hExUpper : excess≤2*(k*X-N)-(X-P))
    (hJ : j*(k/2)≤X) (hGood : good+nonsimple≤p+missing)
    (hDim : p≤j+(N-n)+nsmall) (hMiss : missing*(1-1/(2*k))≤excess+nonsimple)
    (hNon : 0≤nonsimple ∧ nonsimple≤X) (hSmN : nsmall≤4*V)
    (hSmM : small≤2*V/k)
    (hDeficit : (P-good-small)/2≤k*T) :
    τ≤k-1+1/(2*k)+5/k^2 := by
  have hkP : 0<k := by linarith
  have hd : 0<k-1 := by linarith
  let a := P/X
  let r := (N-n)/X
  let u := (k*X-n)/X
  let v := V/X
  let b := 2*u-1+a
  let γ := k*(τ-(k-1))
  have ha0 : 0≤a := div_nonneg hP.1 hX.le
  have ha : a≤1 := (div_le_iff₀ hX).mpr (by linarith only [hP.2])
  have hr : 0≤r := div_nonneg (sub_nonneg.mpr hN) hX.le
  have hu0 : 0≤u := div_nonneg (sub_nonneg.mpr hNX) hX.le
  have hv0 : 0≤v := div_nonneg hV hX.le
  have hγ : 0≤γ := mul_nonneg hkP.le (sub_nonneg.mpr hτ.le)
  have hEq : 1-γ=(k-1)/k*(u+v)+k*closure/X := by
    calc
      _ = k*((k-1+1/k-τ)*X)/X := by
        dsimp [γ]; field_simp [hkP.ne',hX.ne'] <;> ring
      _ = _ := by
        rw [hGap]
        dsimp [u,v]
        field_simp [hkP.ne',hX.ne'] <;> ring
  have hUV : u+v≤k/(k-1) := by
    have hh : 0≤k*closure/X := by positivity
    have hProd : (k-1)/k*(u+v) ≤ 1 := by linarith only [hEq,hh,hγ]
    apply (le_div_iff₀ hd).mpr
    have h' := (div_le_iff₀ hkP).mp (show (k-1)*(u+v)/k≤1 by
      rw [mul_div_right_comm]; exact hProd)
    linarith only [h']
  have hCl' : γ*a+k*T/X ≤ 2*(1-γ)-2*(k-1)/k*(u+v) := by
    have hh := (mul_le_mul_of_nonneg_left hCharge hkP.le)
    have hz := (div_le_div_of_nonneg_right hh hX.le)
    have hLeft : k*((τ-(k-1))*P+T)/X = γ*a+k*T/X := by
      dsimp [γ,a]; ring
    rw [hLeft] at hz
    calc
      _ ≤ k*(2*closure)/X := hz
      _ = _ := by rw [hEq]; ring
  have hEx' : excess/X≤b-2*r := by
    apply (div_le_iff₀ hX).mpr
    have hh : (b-2*r)*X = 2*(k*X-N)-(X-P) := by
      dsimp [b,r,u,a]; field_simp [hX.ne']; ring
    rwa [hh]
  have hex0 : 0≤excess/X := div_nonneg hEx hX.le
  have hb : 0≤b := (hex0.trans hEx').trans (sub_le_self b (mul_nonneg (by norm_num) hr))
  have hJ' : j/X≤2/k := by
    apply (div_le_iff₀ hX).mpr
    have hh := (mul_le_mul_of_nonneg_right hJ (show 0≤(2:ℝ)/k by positivity))
    have h1 : j*(k/2)*(2/k)=j := by field_simp [hkP.ne'] <;> ring
    rw [h1,mul_comm X] at hh
    exact hh
  have hMiss' : missing≤(1+1/k)*(excess+nonsimple) := by
    have hδ : 0<1-1/(2*k) := by
      have h := (div_lt_iff₀ (show 0<2*k by positivity)).mpr (show (1:ℝ)*1 < 1*(2*k) by linarith)
      linarith only [h]
    have hc : 1≤(1+1/k)*(1-1/(2*k)) := by
      have hh : (1+1/k)*(1-1/(2*k))-1 = (k-1)/(2*k^2) := by field_simp [hkP.ne']; ring
      linarith only [hh,show 0≤(k-1)/(2*k^2) by positivity]
    have h1 := (mul_le_mul_of_nonneg_right hc (add_nonneg hEx hNon.1))
    rw [one_mul] at h1
    apply le_of_mul_le_mul_right _ hδ
    calc
      _ ≤ (1+1/k)*(1-1/(2*k))*(excess+nonsimple) := hMiss.trans h1
      _ = _ := by ring
  have hRigid : (a-b+r-4*v)/2-5/k≤k*T/X := by
    apply rigidity_charge_from_global_counts k a b r u v (k*T/X) (good/X) (nsmall/X)
      (small/X) (j/X) (p/X) (missing/X) (excess/X) (nonsimple/X) hk ha
      ((le_add_of_nonneg_right hv0).trans hUV) ((le_add_of_nonneg_left hu0).trans hUV) rfl hr
      (div_nonneg hEx hX.le) hEx' hJ'
    · simpa only [← add_div] using div_le_div_of_nonneg_right hGood hX.le
    · have hh := div_le_div_of_nonneg_right hDim hX.le
      simpa only [add_div,r] using hh
    · have hh := div_le_div_of_nonneg_right hMiss' hX.le
      simpa only [mul_div_assoc,add_div] using hh
    · exact (div_le_iff₀ hX).mpr (by linarith only [hNon.2])
    · simpa only [mul_div_assoc,v] using div_le_div_of_nonneg_right hSmN hX.le
    · have hh := div_le_div_of_nonneg_right hSmM hX.le
      calc
        _ ≤ (2*V/k)/X := hh
        _ = _ := by unfold v; ring
    · have hh := div_le_div_of_nonneg_right hDeficit hX.le
      calc
        _ = ((P-good-small)/2)/X := by unfold a; ring
        _ ≤ _ := hh
  have hUV' : u+v≤2 := hUV.trans ((div_le_iff₀ hd).mpr (by linarith only [hk]))
  have hEnd := half_coefficient_terminal k γ a b r u v (k*T/X) 5 hk ha0 hb hr
    (by norm_num) hUV' (by dsimp [b]; ring) hCl' hRigid
  apply le_of_mul_le_mul_left _ hkP
  have hRight : k*(k-1+1/(2*k)+5/k^2)=k*(k-1)+1/2+5/k := by field_simp [hkP.ne']; ring
  rw [hRight]
  have hNice : (2+5/2:ℝ)≤5 := by norm_num
  have h := div_le_div_of_nonneg_right hNice hkP.le
  dsimp [γ] at hEnd
  nlinarith only [hEnd,h]

#print axioms rigidity_finish_unnormalized
end MatroidBounds
