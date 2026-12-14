import Suite.PrattResumeLabelRenewalSparseIntegrated
import Suite.PrattResumeLabelRootForcingModel

namespace Pratt
open Filter
open scoped BigOperators Classical Interval Topology
noncomputable section
set_option maxHeartbeats 3300000

theorem pratt_label_tail_absorb (a b Z : ℝ) (ha : 0<a) (hab : b<a)
    (ha' : a<1/2) (hZ : 1≤Z) :
    let V := Z^(3/a)
    let W := Z^(-1-b)
    (Real.log Z/Z)*Z^(-a)≤(1/(a-b))*W ∧
      Real.log Z/Z^5≤W ∧ V^(-a)≤W ∧ 1/Z^2≤W ∧ 1/V≤W := by
  dsimp only
  let V := Z^(3/a)
  let W := Z^(-1-b)
  let δ := a-b
  have hδ : 0<δ := sub_pos.mpr hab
  have hZp : 0<Z := by linarith
  have hL : 0≤Real.log Z := Real.log_nonneg hZ
  have hW : 0≤W := Real.rpow_nonneg hZp.le _
  have hT : Real.log Z≤Z^δ/δ := by
    have H := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hZp δ)
    rw [Real.log_rpow hZp] at H
    apply (le_div_iff₀ hδ).mpr
    linarith
  have hMain : (Real.log Z/Z)*Z^(-a)≤(1/δ)*W := by
    have H := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hT hZp.le)
      (Real.rpow_nonneg hZp.le (-a))
    refine H.trans_eq ?_
    rw [show Z^δ/δ/Z*Z^(-a)=(1/δ)*((Z^δ/Z)*Z^(-a)) by ring,
      show Z^δ/Z=Z^δ/Z^(1:ℝ) by rw [Real.rpow_one],
      ←Real.rpow_sub hZp,←Real.rpow_add hZp]
    unfold W δ
    congr 2
    ring
  have hB : 2≤3/a := (le_div_iff₀ ha).mpr (by linarith)
  have hL' : Real.log Z≤Z := (Real.log_le_sub_one_of_pos hZp).trans (by linarith)
  have h₂ : 1/Z^2≤W := by
    rw [one_div,←Real.rpow_natCast,←Real.rpow_neg hZp.le]
    exact Real.rpow_le_rpow_of_exponent_le hZ (by push_cast; linarith)
  have h₃ : 1/V≤W := by
    unfold V W
    rw [one_div,←Real.rpow_neg hZp.le]
    exact Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
  have h₄ : V^(-a)≤W := by
    unfold V W
    rw [←Real.rpow_mul hZp.le,show (3/a)*(-a)= -3 by field_simp [ha.ne'] <;> ring]
    exact Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
  have h₅ : Real.log Z/Z^5≤W := by
    refine (div_le_div_of_nonneg_right hL' (by positivity : 0≤Z^5)).trans ?_
    rw [show Z/Z^5=1/Z^4 by field_simp [hZp.ne'] <;> ring_nf <;> simp,
      one_div,←Real.rpow_natCast,←Real.rpow_neg hZp.le]
    exact Real.rpow_le_rpow_of_exponent_le hZ (by push_cast; linarith)
  exact ⟨hMain,h₅,h₄,h₂,h₃⟩

/-- The literal source large-label tail with arbitrary exponent b<1/2,
and the actual summable limiting measure. The one external premise H is
explicit. Positivity of individual coordinates and subsequent normal
order theorems are not built into this result. -/
theorem pratt_labels_large_tail_source (H : PrattLabelsExternalH) (b : ℝ)
    (hb : 0<b) (hb' : b<1/2) :
    ∃ K Z₀ : ℝ,0<K ∧ 4≤Z₀ ∧ ∃ c : ℕ→ℝ,
      (∀ q,0≤c q) ∧ (∀ q,¬q.Prime→c q=0) ∧ Summable c ∧
      (∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) ∧
      ∀ Z : ℝ,Z₀≤Z →
      Summable (fun q : ℕ=>if Real.exp Z<(q:ℝ) then |c q-prattLabelRootModel q| else 0) ∧
        (∑' q : ℕ,if Real.exp Z<(q:ℝ) then |c q-prattLabelRootModel q| else 0)
          ≤K*Z^(-1-b) := by
  let a := (b+1/2)/2
  have hab : b<a := by unfold a; linarith
  have ha : 0<a := hb.trans hab
  have ha' : a<1/2 := by unfold a; linarith
  let B := 3/a
  have hB : 1<B := (lt_div_iff₀ ha).mpr (by linarith)
  obtain ⟨K,Z₀,hK,hZ₀,c,hC,hP,hSum,hTc,HK⟩:=pratt_labels_renewal_sparse_integrated H a B ha ha' hB
  let L := 10+4*(3+2*prattLabelMertensError)
  have hL : 0≤L := by unfold L; linarith [pratt_label_mertens_error_nonneg]
  have hδ : 0<a-b := sub_pos.mpr hab
  let C := K*(1/(a-b)+2)+2*L
  have hC' : 0<C := by unfold C; positivity
  refine ⟨C,Z₀,hC',hZ₀,c,hC,hP,hSum,hTc,?_⟩
  intro Z hZ
  let V := Z^B
  have hZ₄ : 4≤Z := hZ₀.trans hZ
  have hZ₁ : 1≤Z := by linarith
  have hZ₂ : 2≤Z := by linarith
  have hV : Z≤V := by
    simpa only [V,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hZ₁ hB.le
  let d (q : ℕ) : ℝ := if Real.exp Z<(q:ℝ) then |c q-prattLabelRootModel q| else 0
  let g (q : ℕ) : ℝ := if Real.exp Z<(q:ℝ) then
    (if 0≤c q-prattLabelRootModel q then 1 else -1) else 0
  have hgz (q : ℕ) (hq : (q:ℝ)≤Real.exp Z) : g q=0 := if_neg (not_lt_of_ge hq)
  have hg (q : ℕ) (_ : q.Prime) : |g q|≤1 := by
    by_cases h : Real.exp Z<(q:ℝ)
    · unfold g; rw [if_pos h]; split <;> norm_num
    · unfold g; rw [if_neg h]; norm_num
  have hG (q : ℕ) : |g q|≤1 := by
    by_cases h : Real.exp Z<(q:ℝ)
    · unfold g; rw [if_pos h]; split <;> norm_num
    · unfold g; rw [if_neg h]; norm_num
  have hD (q : ℕ) : g q*(c q-prattLabelRootModel q)=d q := by
    unfold d g
    by_cases h : Real.exp Z<(q:ℝ)
    · rw [if_pos h,if_pos h]
      split
      · rename_i H; rw [one_mul,abs_of_nonneg H]
      · rename_i H; rw [neg_one_mul,abs_of_neg (lt_of_not_ge H)]
    · rw [if_neg h,if_neg h,zero_mul]
  have hGsum : Summable (fun q=>g q*c q) :=
    (Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun q=>by
      rw [abs_mul,abs_of_nonneg (hC q)]
      exact mul_le_of_le_one_left (hC q) (hG q)) hSum).of_abs
  have ⟨hRsum,hRoot⟩:=pratt_label_root_forcing_model Z V hZ₂ hV g hgz hg
  have hDsum : Summable d := (hGsum.sub hRsum).congr (fun q=>by rw [←hD,mul_sub])
  refine ⟨hDsum,?_⟩
  have HU := HK Z hZ g hgz hg
  let U := (∫ t in Z..V,prattLabelRenewalProfile g t/t)
  have Hsum : (∑' q,d q) = (∑' q,g q*c q)-(∑' q,g q*prattLabelRootModel q) := by
    rw [←hGsum.tsum_sub hRsum]
    exact tsum_congr (fun q=>by rw [←hD,mul_sub])
  change (∑' q,d q)≤C*Z^(-1-b)
  rw [Hsum]
  refine (le_abs_self _).trans ?_
  rw [show (∑' q,g q*c q)-(∑' q,g q*prattLabelRootModel q)=
      ((∑' q,g q*c q)-U)+(U-(∑' q,g q*prattLabelRootModel q)) by ring]
  have H := (abs_add_le _ _).trans (add_le_add HU hRoot)
  refine H.trans ?_
  obtain ⟨H₁,H₂,H₃,H₄,H₅⟩:=pratt_label_tail_absorb a b Z ha hab ha' hZ₁
  change (Real.log Z/Z)*Z^(-a)≤(1/(a-b))*Z^(-1-b) at H₁
  change V^(-a)≤Z^(-1-b) at H₃
  change 1/V≤Z^(-1-b) at H₅
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add H₁ H₂) H₃) hK.le)
    (mul_le_mul_of_nonneg_left (add_le_add H₄ H₅) hL)).trans_eq (by unfold C; ring)

#print axioms pratt_labels_large_tail_source
end
end Pratt
