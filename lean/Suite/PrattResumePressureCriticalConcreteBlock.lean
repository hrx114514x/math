import Suite.PrattResumePressureCriticalBlocks
namespace Pratt
noncomputable section
set_option maxHeartbeats 1900000

/-- A quantitative deterministic form of the middle-block selection
in the growing-tuple argument. This uses a true height witness of
length h and lower bound on all its eligible late prime labels. -/
theorem pratt_critical_actual_growing_middle_block
    {p h k j N : ℕ} (hp : p.Prime) (hh : h≤height p)
    (hfit : k+N*j≤h) (hN : 0<N)
    (b A : ℝ) (hb : 0<b) (hk : 0<k) (hA : 0<A)
    (hHeight : ∀ r : ℕ, r.Prime → k≤height r → b*(height r:ℝ)≤Real.log (r:ℝ))
    (hTop : Real.log (p:ℝ)≤(h:ℝ)^A)
    (hBudget : A*Real.log (h:ℝ)-Real.log (b*(k:ℝ))≤(N:ℝ)*Real.log (3/2:ℝ)) :
    ∃ q w, cutoffPrimeWord 2 q w ∧ readPrimePath q w=p ∧ w.length=h ∧
      ∃ i<N, ∃ s r : ℕ, ∃ v : List ℕ,
        s=readPrimePath q (w.take (k+i*j)) ∧
        r=readPrimePath q (w.take (k+(i+1)*j)) ∧
        cutoffPrimeWord 2 s v ∧ v.length=j ∧ readPrimePath s v=r ∧
        k+i*j≤height s ∧ s.Prime ∧ r.Prime ∧
        b*(k:ℝ)≤Real.log (s:ℝ) ∧
        Real.log (r:ℝ)≤(3/2:ℝ)*Real.log (s:ℝ) ∧
        ∀ Q : ℕ, 2≤Q → Q<s → s≤2*Q → v.prod≤Q^2 := by
  obtain ⟨q,w,W,hw,hlen⟩ := (pratt_exact_height_word_iff p h hp).mp hh
  have fit : k+N*j≤w.length := by rwa [hlen]
  have hkW : k≤w.length := by omega
  let u := readPrimePath q (w.take k)
  let v := readPrimePath q (w.take (k+N*j))
  have uP : u.Prime := (W.2 k hkW).2
  have vP : v.Prime := (W.2 _ fit).2
  have uH : k≤height u := (pratt_exact_word_cut W k hkW).2.2.2
  have uLog : b*(k:ℝ)≤Real.log (u:ℝ) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast uH) hb.le).trans (hHeight u uP uH)
  have vLe : v≤p := by
    rw [←hw]
    have E := pratt_read_prefix_monotone W fit
    simpa [v,List.take_length] using E
  have vLog : Real.log (v:ℝ)≤(h:ℝ)^A :=
    (Real.log_le_log (by exact_mod_cast vP.pos) (by exact_mod_cast vLe)).trans hTop
  have kpos : 0<b*(k:ℝ) := mul_pos hb (by exact_mod_cast hk)
  have hpos : 0<(h:ℝ) := by exact_mod_cast (show 0<h by omega)
  have vLogPos : 0<Real.log (v:ℝ) := Real.log_pos (by exact_mod_cast vP.one_lt)
  have budget : Real.log (Real.log (v:ℝ))-Real.log (Real.log (u:ℝ))≤
      (N:ℝ)*Real.log (3/2:ℝ) := by
    have H₁ := Real.log_le_log vLogPos vLog
    have H₂ := Real.log_le_log kpos uLog
    rw [Real.log_rpow hpos] at H₁
    linarith only [H₁,H₂,hBudget]
  obtain ⟨i,hi,s,t,m,hs,ht,hM,hJ,hEnd,hStart,sP,tP,growth⟩ :=
    pratt_actual_short_log_growth_segment W k j N hN fit (Real.log (3/2:ℝ)) budget
  rw [Real.exp_log (by norm_num : (0:ℝ)<3/2)] at growth
  have H : k≤height s := (Nat.le_add_right k _).trans hStart
  have low : b*(k:ℝ)≤Real.log (s:ℝ) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast H) hb.le).trans (hHeight s sP H)
  exact ⟨q,w,W,hw,hlen,i,hi,s,t,m,hs,ht,hM,hJ,hEnd,hStart,sP,tP,low,growth,
    fun Q hQ hQs hsQ=>pratt_log_growth_segment_prod_dyadic hQ hQs hsQ hEnd growth⟩

#print axioms pratt_critical_actual_growing_middle_block
end
end Pratt
