import Suite.FranklV10Minimal

namespace FranklV10Compact
open Set Filter Finset Real FranklPivotPrice FranklStrictPerturbation
  FranklScalarNoLocalMax FranklV10Minimal
open scoped Classical Topology
noncomputable section

theorem charge_continuous {m k : ℝ} (hk : 0 < k) (hkm : k < m) :
    Continuous (charge m k) := by
  let U := harmonic k
  let W := (m-k)/m
  have hU : 0 < U := harmonic_pos hk
  have hW : 0 < W := div_pos (sub_pos.mpr hkm) (hk.trans hkm)
  rw [continuous_iff_continuousAt]
  intro t
  by_cases h : t = 1
  · subst t
    have hlin : ContinuousAt (fun t : ℝ => U*t) 1 := (continuous_const.mul continuous_id).continuousAt
    apply hlin.congr
    let δ := min 1 (exp (- (2*U/W)))
    have hδ : 0 < δ := lt_min one_pos (exp_pos _)
    filter_upwards [Metric.ball_mem_nhds (1:ℝ) hδ] with t ht
    by_cases he : t=1
    · simp [charge,he,U]
    · have ha : |1-t| < δ := by rwa [Metric.mem_ball,Real.dist_eq,abs_sub_comm] at ht
      have ha' : |1-t| < exp (- (2*U/W)) := ha.trans_le (min_le_right _ _)
      have hap : 0 < |1-t| := abs_pos.mpr (by intro e; apply he; linarith)
      have hl := log_lt_log hap ha'
      rw [log_abs,log_exp] at hl
      have hineq : 2*U ≤ W*(-log (1-t)) := by
        have hh := (div_lt_iff₀ hW).mp (show 2*U/W < -log (1-t) by linarith)
        linarith
      have ht' : t < 2 := by
        have hh := (abs_lt.mp (ha.trans_le (min_le_left _ _))).1
        linarith
      have hle : U*t ≤ W*(-log (1-t)) :=
        (show U*t ≤ 2*U by nlinarith).trans hineq
      symm
      rw [charge,if_neg he]
      exact min_eq_left hle
  · have hh : 1-t ≠ 0 := by intro e; apply h; linarith
    have hlog : ContinuousAt (fun z : ℝ => log (1-z)) t :=
      (continuousAt_log hh).comp (continuous_const.sub continuous_id).continuousAt
    have hct : ContinuousAt (fun z : ℝ => min (U*z) (W*(-log (1-z)))) t :=
      (continuous_const.mul continuous_id).continuousAt.min
        (continuousAt_const.mul hlog.neg)
    apply hct.congr
    have hn : {z : ℝ | z ≠ 1} ∈ 𝓝 t :=
      isOpen_compl_singleton.mem_nhds (show t ∈ {1}ᶜ from h)
    filter_upwards [hn] with z hz
    simp [charge,hz,U,W]

abbrev Pair := (ℕ → ℝ) × (ℕ → ℝ)

def box : Set (ℕ → ℝ) := Set.univ.pi (fun _ : ℕ => Set.Icc (0:ℝ) 1)

def constraints (n : ℕ) : Set Pair :=
  {p | Antitone p.1 ∧ ∀ j<n, budget p.1 p.2 j ≤ 1}

def domain (n : ℕ) : Set Pair := (box ×ˢ box) ∩ constraints n

theorem continuous_budget (j : ℕ) : Continuous fun p : Pair => budget p.1 p.2 j := by
  unfold budget
  exact ((continuous_apply j).comp continuous_fst).add
    (continuous_finset_sum _ (fun i _ => ((continuous_apply i).comp continuous_snd).mul
      ((continuous_apply i).comp continuous_fst)))

theorem domain_compact (n : ℕ) : IsCompact (domain n) := by
  have hb : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hc : IsClosed (constraints n) := by
    have horder : IsClosed {p : Pair | Antitone p.1} := by
      rw [show {p : Pair | Antitone p.1} =
          ⋂ (i : ℕ) (j : ℕ) (_ : i ≤ j), {p : Pair | p.1 j ≤ p.1 i} by
        ext p; simp [Antitone]]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le ((continuous_apply j).comp continuous_fst)
          ((continuous_apply i).comp continuous_fst)
    have hbudget : IsClosed {p : Pair | ∀ j<n, budget p.1 p.2 j ≤ 1} := by
      rw [show {p : Pair | ∀ j<n, budget p.1 p.2 j ≤ 1} =
          ⋂ (j : ℕ) (_ : j<n), {p : Pair | budget p.1 p.2 j ≤ 1} by
        ext p; simp]
      exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (continuous_budget j) continuous_const
    exact horder.inter hbudget
  exact (hb.prod hb).inter_right hc

def potential (n : ℕ) (p : Pair) :=
  (∏ j ∈ range n, p.1 j) * exp ((n:ℝ)*(∑ j ∈ range (n-1), charge n ((j:ℝ)+1) (p.2 j)))

theorem continuous_potential (n : ℕ) : Continuous (potential n) := by
  apply (continuous_finset_prod _ (fun j _ => (continuous_apply j).comp continuous_fst)).mul
  apply continuous_exp.comp
  apply continuous_const.mul
  apply continuous_finset_sum _
  intro j hj
  have h := mem_range.mp hj
  have hn : ((j:ℝ)+1) < n := by exact_mod_cast (show j+1<n by omega)
  exact (charge_continuous (by positivity) hn).comp ((continuous_apply j).comp continuous_snd)

theorem potential_eq_exp {n : ℕ} {x c : ℕ → ℝ} (hn : 0 < n)
    (hx : ∀ j<n, 0 < x j) : potential n (x,c) = exp ((n:ℝ)*objective n x c) := by
  have hN : (n:ℝ) ≠ 0 := by positivity
  have hp := prod_pos (fun j hj => hx j (mem_range.mp hj))
  unfold potential objective
  dsimp
  rw [mul_add,← mul_div_assoc,mul_div_cancel_left₀ _ hN,exp_add,
    ← log_prod _ x (fun j hj => (hx j (mem_range.mp hj)).ne'),exp_log hp]

def keep (n : ℕ) (f : ℕ → ℝ) (j : ℕ) : ℝ := if j<n then f j else 0

theorem keep_domain {n : ℕ} {x c : ℕ → ℝ} (hf : Feasible n x c) :
    (keep n x,keep (n-1) c) ∈ domain n := by
  obtain ⟨hx,ho,hc,hb⟩ := hf
  have hxb (j : ℕ) (hj : j<n) : x j ≤ 1 := by
    have hs : 0 ≤ ∑ k ∈ range j, c k*x k := by
      apply sum_nonneg
      intro i hi
      have hii := mem_range.mp hi
      exact mul_nonneg (hc _ (by omega)).1 (hx _ (by omega)).le
    unfold budget at hb
    linarith [hb j hj]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro j _
    by_cases h : j<n
    · exact ⟨by simpa [keep,h] using (hx j h).le,by simpa [keep,h] using hxb j h⟩
    · simp [keep,h]
  · intro j _
    by_cases h : j<n-1
    · exact ⟨by simpa [keep,h] using (hc j h).1,by simpa [keep,h] using (hc j h).2⟩
    · simp [keep,h]
  · intro i j hij
    by_cases hj : j<n
    · have hi : i<n := hij.trans_lt hj
      simpa [keep,hi,hj] using ho hij
    · by_cases hi : i<n
      · simpa [keep,hi,hj] using (hx i hi).le
      · simp [keep,hi,hj]
  · intro j hj
    have hbEq : budget (keep n x) (keep (n-1) c) j = budget x c j := by
      unfold budget
      rw [keep,if_pos hj]
      congr 1
      apply sum_congr rfl
      intro i hi
      have hii := mem_range.mp hi
      rw [keep,if_pos (show i<n-1 by omega),keep,if_pos (by omega)]
    rw [hbEq]
    exact hb j hj

theorem keep_potential (n : ℕ) (x c : ℕ → ℝ) :
    potential n (keep n x,keep (n-1) c) = potential n (x,c) := by
  unfold potential
  have h₁ : (∏ j ∈ range n, keep n x j) = ∏ j ∈ range n, x j := by
    apply prod_congr rfl
    intro j hj
    simp [keep,mem_range.mp hj]
  have h₂ : (∑ j ∈ range (n-1), charge n ((j:ℝ)+1) (keep (n-1) c j)) =
      ∑ j ∈ range (n-1), charge n ((j:ℝ)+1) (c j) := by
    apply sum_congr rfl
    intro j hj
    simp [keep,mem_range.mp hj]
  simp only [h₁,h₂]

/-- The normalized logarithmic problem really has a positive optimizer:
the continuous exponentiated product objective is zero at the boundary
where any of the relevant row weights vanishes. -/
theorem normalized_max_exists (n : ℕ) (hn : 0 < n) :
    ∃ x c, Feasible n x c ∧ ∀ y d, Feasible n y d → objective n y d ≤ objective n x c := by
  let p₀ : Pair := (fun _ => 1,fun _ => 0)
  have hf₀ : Feasible n p₀.1 p₀.2 :=
    ⟨by simp [p₀],antitone_const,by simp [p₀],by simp [budget,p₀]⟩
  have h₀ : (keep n p₀.1,keep (n-1) p₀.2) ∈ domain n := keep_domain hf₀
  obtain ⟨p,hp,hm⟩ := (domain_compact n).exists_isMaxOn ⟨_,h₀⟩
    (continuous_potential n).continuousOn
  have hpp : 0 < potential n p := by
    have hh := hm h₀
    change potential n (keep n p₀.1,keep (n-1) p₀.2) ≤ potential n p at hh
    rw [keep_potential] at hh
    exact (show 0 < potential n p₀ by simp [potential,p₀,exp_pos]).trans_le hh
  have hxx : ∀ j<n, 0 < p.1 j := by
    intro j hj
    have hxj := (hp.1.1 j (mem_univ _)).1
    by_cases h : 0 < p.1 j
    · exact h
    exfalso
    have he : p.1 j = 0 := le_antisymm (le_of_not_gt h) hxj
    have hz : ∏ i ∈ range n, p.1 i = 0 := prod_eq_zero (mem_range.mpr hj) he
    unfold potential at hpp
    rw [hz,zero_mul] at hpp
    exact (lt_irrefl _ hpp)
  have hf : Feasible n p.1 p.2 :=
    ⟨hxx,hp.2.1,(fun j _ => hp.1.2 j (mem_univ _)),hp.2.2⟩
  refine ⟨p.1,p.2,hf,?_⟩
  intro y d hy
  have hh := hm (keep_domain hy)
  change potential n (keep n y, keep (n-1) d) ≤ potential n (p.1,p.2) at hh
  rw [keep_potential,potential_eq_exp hn hy.1,potential_eq_exp hn hxx,exp_le_exp] at hh
  exact le_of_mul_le_mul_left hh (by positivity : (0:ℝ)<n)

theorem minimal_optimizer_exists (n : ℕ) (hn : 0 < n) :
    ∃ x c, MinimalOptimizer n x c := by
  obtain ⟨x₀,c₀,hf₀,hm₀⟩ := normalized_max_exists n hn
  let P (s : ℕ) := ∃ x c, Feasible n x c ∧ objective n x c=objective n x₀ c₀ ∧
    (support n c).card=s
  have he : ∃ s, P s := ⟨(support n c₀).card,x₀,c₀,hf₀,rfl,rfl⟩
  obtain ⟨x,c,hf,heq,hs⟩ := Nat.find_spec he
  refine ⟨x,c,hf,?_⟩
  intro y d hd hbetter
  rw [heq] at hbetter
  have hy := le_antisymm (hm₀ y d hd) hbetter
  refine ⟨hy.trans heq.symm,?_⟩
  rw [hs]
  exact Nat.find_min' he ⟨y,d,hd,hy,rfl⟩

end
end FranklV10Compact
#print axioms FranklV10Compact.charge_continuous
#print axioms FranklV10Compact.normalized_max_exists
#print axioms FranklV10Compact.minimal_optimizer_exists
