import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators Classical Topology ENNReal
noncomputable section

def prattDiscreteCDF (p : ℕ→ℝ) (n : ℕ) : ℝ :=
  ∑ k∈Finset.range (n+1),p k

def prattDiscreteQuantile (p : ℕ→ℝ) (u : ℝ) : ℕ :=
  if h : ∃ n, u≤prattDiscreteCDF p n then Nat.find h else 0

theorem pratt_discrete_CDF_mono (p : ℕ→ℝ) (hp : ∀ q,0≤p q) :
    Monotone (prattDiscreteCDF p) :=
  fun _ _ h=>Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ h)) (fun k _ _=>hp k)

theorem pratt_discrete_quantile_le (p : ℕ→ℝ)
    (hp : ∀ q,0≤p q) (hSum : HasSum p 1) (u : ℝ) (hu : u<1) (n : ℕ) :
    prattDiscreteQuantile p u≤n ↔ u≤prattDiscreteCDF p n := by
  have hT : Tendsto (prattDiscreteCDF p) atTop (𝓝 1) := by
    exact hSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  obtain ⟨k,hk⟩:=eventually_atTop.mp (hT.eventually (eventually_gt_nhds hu))
  have h : ∃ k,u≤prattDiscreteCDF p k := ⟨k,(hk k le_rfl).le⟩
  unfold prattDiscreteQuantile
  rw [dif_pos h]
  exact ⟨fun H=>(Nat.find_spec h).trans (pratt_discrete_CDF_mono p hp H),
    fun H=>Nat.find_min' h H⟩

theorem pratt_discrete_quantile_positive_support (p : ℕ→ℝ)
    (hp : ∀ q,0≤p q) (hSum : HasSum p 1) (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) :
    0<p (prattDiscreteQuantile p u) := by
  let q := prattDiscreteQuantile p u
  have hle : u≤prattDiscreteCDF p q :=
    (pratt_discrete_quantile_le p hp hSum u hu.2 q).mp le_rfl
  by_contra! hn
  have hZero : p q=0 := le_antisymm hn (hp q)
  by_cases hq : q=0
  · rw [hq,prattDiscreteCDF] at hle
    simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton] at hle
    rw [hq] at hZero
    rw [hZero] at hle
    exact not_le_of_gt hu.1 hle
  · let k := q-1
    have H : k+1=q := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hq)
    have hEq : prattDiscreteCDF p q=prattDiscreteCDF p k := by
      unfold prattDiscreteCDF
      rw [←H,Finset.sum_range_succ,H,hZero,add_zero]
    rw [hEq] at hle
    have HH := (pratt_discrete_quantile_le p hp hSum u hu.2 k).mpr hle
    have hQ : q≤k := HH
    omega

theorem pratt_discrete_quantile_uniform_CDF (p : ℕ→ℝ)
    (hp : ∀ q,0≤p q) (hSum : HasSum p 1) (n : ℕ) :
    volume {u : ℝ | u∈Ioo (0:ℝ) 1 ∧ prattDiscreteQuantile p u≤n}=
      ENNReal.ofReal (prattDiscreteCDF p n) := by
  have h₀ : 0≤prattDiscreteCDF p n := Finset.sum_nonneg (fun k _=>hp k)
  have h₁ : prattDiscreteCDF p n≤1 :=
    (hSum.summable.sum_le_tsum (Finset.range _) (fun k _=>hp k)).trans_eq hSum.tsum_eq
  let C := prattDiscreteCDF p n
  have hSet : {u : ℝ | u∈Ioo (0:ℝ) 1 ∧ prattDiscreteQuantile p u≤n}=Ioc 0 C∩Iio 1 := by
    ext u
    simp only [mem_setOf_eq,mem_Ioo,mem_inter_iff,mem_Ioc,mem_Iio]
    constructor
    · intro hu
      exact ⟨⟨hu.1.1,(pratt_discrete_quantile_le p hp hSum u hu.1.2 n).mp hu.2⟩,hu.1.2⟩
    · intro hu
      exact ⟨⟨hu.1.1,hu.2⟩,(pratt_discrete_quantile_le p hp hSum u hu.2 n).mpr hu.1.2⟩
  rw [hSet]
  have HE : (Ioc 0 C∩Iio (1:ℝ) : Set ℝ)=ᵐ[volume] (Ioc 0 C : Set ℝ) := by
    filter_upwards [(Set.countable_singleton (1:ℝ)).ae_not_mem volume] with u hu
    apply propext
    constructor
    · exact And.left
    · intro h
      exact ⟨h,lt_of_le_of_ne (h.2.trans h₁) (fun H=>hu (Set.mem_singleton_iff.mpr H))⟩
  rw [measure_congr HE,Real.volume_Ioc,sub_zero]


theorem pratt_discrete_quantile_uniform_upper (p : ℕ→ℝ)
    (hp : ∀ q,0≤p q) (hSum : HasSum p 1) (n : ℕ) :
    {u : ℝ | u∈Ioo (0:ℝ) 1 ∧ n<prattDiscreteQuantile p u}
      = Ioo (prattDiscreteCDF p n) 1 := by
  ext u
  simp only [mem_setOf_eq,mem_Ioo]
  have h₀ : 0≤prattDiscreteCDF p n := Finset.sum_nonneg (fun k _=>hp k)
  constructor
  · intro h
    exact ⟨lt_of_not_ge (fun H=>not_le_of_gt h.2 ((pratt_discrete_quantile_le p hp hSum u h.1.2 n).mpr H)),h.1.2⟩
  · intro h
    exact ⟨⟨h₀.trans_lt h.1,h.2⟩,
      lt_of_not_ge (fun H=>not_le_of_gt h.1 ((pratt_discrete_quantile_le p hp hSum u h.2 n).mp H))⟩

theorem pratt_exponential_quantile_uniform_upper (t : ℝ) (ht : 0≤t) :
    {u : ℝ | u∈Ioo (0:ℝ) 1 ∧ t < -Real.log (1-u)}
      = Ioo (1-Real.exp (-t)) 1 := by
  ext u
  simp only [mem_setOf_eq,mem_Ioo]
  have H₀ : 0≤1-Real.exp (-t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have H (hu : u<1) : t < -Real.log (1-u) ↔ 1-Real.exp (-t)<u := by
    have h₁ : 0<1-u := by linarith
    rw [show t < -Real.log (1-u) ↔ Real.log (1-u) < -t by constructor <;> intro hh <;> linarith]
    rw [←Real.exp_lt_exp,Real.exp_log h₁]
    constructor <;> intro hh <;> linarith
  constructor
  · intro h
    exact ⟨(H h.1.2).mp h.2,h.1.2⟩
  · intro h
    exact ⟨⟨H₀.trans_lt h.1,h.2⟩,(H h.2).mpr h.1⟩

#print axioms pratt_discrete_quantile_uniform_upper
#print axioms pratt_exponential_quantile_uniform_upper


theorem pratt_nested_upper_interval_mismatch (a b : ℝ) (ha : a≤1) (hb : b≤1) :
    volume ((Ioo a (1:ℝ) \ Ioo b 1) ∪ (Ioo b 1 \ Ioo a 1))=ENNReal.ofReal |a-b| := by
  wlog h : a≤b generalizing a b with H
  · rw [union_comm,abs_sub_comm]
    exact H b a hb ha (le_of_not_ge h)
  have hSub : Ioo b (1:ℝ)⊆Ioo a 1 := Ioo_subset_Ioo_left h
  rw [Set.diff_eq_empty.mpr hSub,union_empty,measure_diff hSub measurableSet_Ioo.nullMeasurableSet
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top),Real.volume_Ioo,Real.volume_Ioo]
  rw [←ENNReal.ofReal_sub _ (sub_nonneg.mpr hb),abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  congr 1
  ring

#print axioms pratt_nested_upper_interval_mismatch


def prattUniformQuantile (p : ℕ→ℝ) (u : ℝ) : ℕ :=
  if u<1 then prattDiscreteQuantile p u else 0

theorem pratt_uniform_quantile_measurable (p : ℕ→ℝ)
    (hp : ∀ q,0≤p q) (hSum : HasSum p 1) :
    Measurable (prattUniformQuantile p) := by
  have H (n : ℕ) : {u : ℝ | prattUniformQuantile p u≤n} =
      Ici 1 ∪ Iic (prattDiscreteCDF p n) := by
    ext u
    simp only [mem_setOf_eq,mem_union,mem_Ici,mem_Iic]
    by_cases h : u<1
    · rw [prattUniformQuantile,if_pos h,pratt_discrete_quantile_le p hp hSum u h,
        or_iff_right (not_le_of_gt h)]
    · simp [prattUniformQuantile,h,le_of_not_gt h]
  have hM (n : ℕ) : MeasurableSet {u : ℝ | prattUniformQuantile p u≤n} := by
    rw [H]
    exact measurableSet_Ici.union measurableSet_Iic
  apply measurable_to_countable'
  intro n
  cases n with
  | zero =>
    have HE : prattUniformQuantile p ⁻¹' ({0}:Set ℕ)={u : ℝ | prattUniformQuantile p u≤0} := by
      ext u
      simp
    rw [HE]
    exact hM 0
  | succ n =>
    have HE : prattUniformQuantile p ⁻¹' ({n+1}:Set ℕ)=
        {u : ℝ | prattUniformQuantile p u≤n+1}\{u : ℝ | prattUniformQuantile p u≤n} := by
      ext u
      simp only [mem_preimage,mem_singleton_iff,mem_diff,mem_setOf_eq]
      omega
    rw [HE]
    exact (hM (n+1)).diff (hM n)

#print axioms pratt_uniform_quantile_measurable

#print axioms pratt_discrete_quantile_uniform_CDF
#print axioms pratt_discrete_quantile_positive_support
end
end Pratt
