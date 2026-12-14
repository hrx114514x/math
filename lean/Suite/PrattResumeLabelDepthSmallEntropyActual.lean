import Suite.PrattResumeLabelDepthSmallEntropyIntegral
import Suite.PrattResumeLabelDepthSmallChildFiniteTail
import Suite.PrattResumeLabelDepthMarkedMassMarginal
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000

theorem pratt_label_marked_log_prefix_linear :
    ∃ C : ℝ,0<C ∧ ∀ v : ℝ,Real.log 2≤v→
      (∑ q∈prattLabelExpPrimeCut v,Real.log (q:ℝ)/((q:ℝ)-1))≤C*v := by
  let J := prattLabelMertensError+4*(∑' n : ℕ,1/(n:ℝ)^(3/2:ℝ))
  let C := (1+J)/Real.log 2
  have hJ : 0≤J := add_nonneg pratt_label_mertens_error_nonneg
    (mul_nonneg (by norm_num) (tsum_nonneg (fun _=>by positivity)))
  have hL : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hL' : Real.log 2≤1 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at H ⊢
    exact H
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro v hv
  let A (u : ℝ) := prattLabelExpPrimeCut u
  let w (q : ℕ) := Real.log (q:ℝ)/((q:ℝ)-1)
  have hW (q : ℕ) (hq : q.Prime) : 0≤w q := by
    unfold w
    have h : (1:ℝ)≤q := by exact_mod_cast hq.one_lt.le
    exact div_nonneg (Real.log_nonneg h) (sub_nonneg.mpr h)
  change (∑ q∈A v,w q)≤_
  by_cases hV : 1≤v
  · have h := (abs_le.mp (pratt_label_marked_log_mass_prefix v hV)).2
    change (∑ q∈A v,w q)-v≤J at h
    have hB : J≤J*v := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hV hJ
    have hc : 1+J≤C := by
      unfold C
      apply (le_div_iff₀ hL).mpr
      exact (mul_le_mul_of_nonneg_left hL' (by positivity)).trans_eq (mul_one _)
    exact (show (∑ q∈A v,w q)≤(1+J)*v by linarith only [h,hB]).trans
      (mul_le_mul_of_nonneg_right hc (hL.le.trans hv))
  · have hS : A v⊆A 1 := by
      unfold A prattLabelExpPrimeCut
      apply Finset.filter_subset_filter
      intro p hp
      obtain ⟨h₁,h₂⟩:=Finset.mem_Icc.mp hp
      exact Finset.mem_Icc.mpr ⟨h₁,h₂.trans (Nat.floor_mono (Real.exp_le_exp.mpr (le_of_not_ge hV)))⟩
    have h1 := (abs_le.mp (pratt_label_marked_log_mass_prefix 1 le_rfl)).2
    change (∑ q∈A 1,w q)-1≤J at h1
    have hL : 1+J=C*Real.log 2 := by unfold C; field_simp [hL.ne']
    calc
      _≤∑ q∈A 1,w q := Finset.sum_le_sum_of_subset_of_nonneg hS
        (fun q hq _=>hW q (Finset.mem_filter.mp hq).2)
      _≤1+J := by linarith
      _=C*Real.log 2 := hL
      _≤_ := mul_le_mul_of_nonneg_left hv hC.le

theorem pratt_labels_depth_small_child_entropy_tail (H : PrattLabelsExternalH) :
    ∃ K : ℝ,0<K ∧ ∀ δ : ℝ,0<δ→δ≤1/2→ ∀ᶠ u : ℝ in atTop,
      (∑ p∈prattLabelExpPrimeCut u,
        ∑ q∈(children p).filter (fun q=>prattLabelChildMass u q≤δ),
          prattLabelChildMass u q*|Real.log (prattLabelChildMass u q)|)/
            ((prattLabelExpPrimeCut u).card:ℝ)≤K*δ*(1+|Real.log δ|) := by
  obtain ⟨K,hK,hKp⟩:=pratt_label_depth_small_child_weighted_bound H
  obtain ⟨C,hC,hCw⟩:=pratt_label_marked_log_prefix_linear
  refine ⟨K*C,by positivity,?_⟩
  intro δ hδ hδ'
  have hd1 : δ≤1 := hδ'.trans (by norm_num)
  have hL : 0<Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [hKp,eventually_ge_atTop (max 1 (Real.log 2/δ))] with u hKp hu
  let v := δ*u
  let A := prattLabelExpPrimeCut v
  let w (q : ℕ) := Real.log (q:ℝ)/((q:ℝ)-1)
  let l (q : ℕ) := Real.log (q:ℝ)
  have hup : 0<u := by linarith [(le_max_left (1:ℝ) (Real.log 2/δ)).trans hu]
  have hv : Real.log 2≤v := by
    have h := (div_le_iff₀ hδ).mp ((le_max_right (1:ℝ) (Real.log 2/δ)).trans hu)
    linarith only [show v=u*δ by unfold v; ring,h]
  have hV : v≤u/2 := by
    have HH := mul_le_mul_of_nonneg_right hδ' hup.le
    change δ*u≤_
    linarith only [HH]
  have hLane (s : ℝ) (hs : s≤v) (q : ℕ) (hq : q.Prime) :
      q∈A.filter (fun q=>l q≤s)↔q∈prattLabelExpPrimeCut s := by
    have hq0 : 0<(q:ℝ) := by exact_mod_cast hq.pos
    simp only [A,l,prattLabelExpPrimeCut,Finset.mem_filter,Finset.mem_Icc,hq,and_true]
    rw [Nat.le_floor_iff (Real.exp_pos _).le,Nat.le_floor_iff (Real.exp_pos _).le]
    have e (a : ℝ) : Real.log (q:ℝ)≤a↔(q:ℝ)≤Real.exp a := by
      rw [←Real.log_le_log_iff hq0 (Real.exp_pos _),Real.log_exp]
    rw [e s]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.trans (Real.exp_le_exp.mpr hs)⟩,h.2⟩⟩
  have hLL (q : ℕ) (hq : q∈A) : Real.log 2≤l q ∧ l q≤v := by
    obtain ⟨hI,hP⟩:=Finset.mem_filter.mp hq
    have hQ : (q:ℝ)≤Real.exp v := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hI).2
    exact ⟨Real.log_le_log (by norm_num) (by exact_mod_cast hP.two_le),
      (Real.log_le_log (by exact_mod_cast hP.pos) hQ).trans_eq (Real.log_exp v)⟩
  have hCum (s : ℝ) (hs : s∈Icc (Real.log 2) v) :
      (∑ q∈A.filter (fun q=>l q≤s),w q)≤C*s := by
    have he : A.filter (fun q=>l q≤s)=prattLabelExpPrimeCut s := by
      ext q
      by_cases hq : q.Prime
      · exact hLane s hs.2 q hq
      · simp [A,prattLabelExpPrimeCut,hq]
    rw [he]
    exact hCw s hs.1
  have ht := pratt_label_small_entropy_weighted_integral A w l (Real.log 2) v u C hL hv
    (hV.trans (by linarith)) hC.le hLL hCum
  have HAP := hKp v hV (fun q=>|Real.log (prattLabelChildMass u q)|) (fun _=>abs_nonneg _)
  simp_rw [prattLabelChildMass,div_le_iff₀ hup]
  refine HAP.trans ?_
  have he : (∑ q∈A,w q*|Real.log (prattLabelChildMass u q)|)=
      ∑ q∈A,w q*Real.log (u/l q) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hPos : 0<l q := hL.trans_le (hLL q hq).1
    have hLe : l q≤u := (hLL q hq).2.trans (hV.trans (by linarith))
    unfold prattLabelChildMass l
    rw [abs_of_nonpos (Real.log_nonpos (div_nonneg hPos.le hup.le)
      ((div_le_one hup).mpr hLe)),Real.log_div hup.ne' hPos.ne',Real.log_div hPos.ne' hup.ne']
    ring
  have hD : Real.log (u/v)=|Real.log δ| := by
    rw [abs_of_nonpos (Real.log_nonpos hδ.le hd1),show u/v=δ⁻¹ by unfold v; field_simp [hup.ne',hδ.ne'] <;> ring,Real.log_inv]
  rw [show (∑ q∈prattLabelExpPrimeCut v,Real.log (q:ℝ)/((q:ℝ)-1)*
      |Real.log (prattLabelChildMass u q)|)=∑ q∈A,w q*|Real.log (prattLabelChildMass u q)| from rfl,he]
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by rw [hD]; unfold v; field_simp [hup.ne']; ring)

#print axioms pratt_labels_depth_small_child_entropy_tail
end
end Pratt
