import Suite.FranklV10ShiftTensor

namespace FranklV10ShiftSmoothing
open Finset Set Real FranklV10Coupling FranklV10ShiftTensor FranklV10ShiftMarkerEntropy
noncomputable section
variable {A : Type*} [Fintype A]

def mixLaw (a : ℝ) (p q : A→ℝ) (x : A) := (1-a)*p x+a*q x

theorem mixLaw_normalized (a : ℝ) (p q : A→ℝ) (hp : ∑ x,p x=1) (hq : ∑ x,q x=1) :
    ∑ x,mixLaw a p q x=1 := by
  simp [mixLaw,sum_add_distrib,←mul_sum,hp,hq]

theorem mixLaw_nonneg {a : ℝ} (ha : 0≤a) (ha' : a≤1) {p q : A→ℝ}
    (hp : ∀ x,0≤p x) (hq : ∀ x,0≤q x) (x : A) : 0≤mixLaw a p q x :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ha') (hp x)) (mul_nonneg ha (hq x))

theorem categorical_entropy_nonneg (p : A→ℝ) (hp : ∀ x,0≤p x) (hP : ∑ x,p x=1) :
    0≤categoricalEntropy p := by
  unfold categoricalEntropy
  apply sum_nonneg
  intro x _
  have hh := (single_le_sum (fun x _ => hp x) (mem_univ x)).trans_eq hP
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hp x) (log_nonpos (hp x) hh))

theorem mixture_entropy_concave {a : ℝ} (ha : 0≤a) (ha' : a≤1) (p q : A→ℝ)
    (hp : ∀ x,0≤p x) (hq : ∀ x,0≤q x) (hP : ∑ x,p x=1) (hQ : ∑ x,q x=1) :
    (1-a)*categoricalEntropy p+a*categoricalEntropy q≤categoricalEntropy (mixLaw a p q) := by
  unfold categoricalEntropy
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hp' : p x≤1 := (single_le_sum (fun x _ => hp x) (mem_univ x)).trans_eq hP
  have hq' : q x≤1 := (single_le_sum (fun x _ => hq x) (mem_univ x)).trans_eq hQ
  exact entropyTerm_unit_concave.2 ⟨hp x,hp'⟩ ⟨hq x,hq'⟩ (sub_nonneg.mpr ha') ha (by ring)

def smoothTensor (p : A→ℝ) (k : ℕ) (c : ℝ) (uniform empty : (Fin k→A)→ℝ) :=
  mixLaw (1/(k:ℝ)) (tensorMass p k) (mixLaw (c/2) empty uniform)

/-- Exact entropy lower bound of the smoothed product input used in
SHIFT §1. Uniform and empty input distributions are otherwise arbitrary. -/
theorem smoothed_tensor_entropy (p : A→ℝ) (k : ℕ) (c : ℝ) (uniform empty : (Fin k→A)→ℝ)
    (hk : 0<k) (hc : 0≤c) (hc' : c≤1)
    (hp : ∀ x,0≤p x) (hP : ∑ x,p x=1)
    (hU₀ : ∀ x,0≤uniform x) (hU : ∑ x,uniform x=1)
    (hE₀ : ∀ x,0≤empty x) (hE : ∑ x,empty x=1) :
    ((k:ℝ)-1)*categoricalEntropy p≤categoricalEntropy (smoothTensor p k c uniform empty) := by
  have hk₀ : 0<(k:ℝ) := by exact_mod_cast hk
  have hk₁ : 1≤(k:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have ha : 0≤1/(k:ℝ) := div_nonneg zero_le_one hk₀.le
  have ha' : 1/(k:ℝ)≤1 := (div_le_one hk₀).mpr hk₁
  have hB₀ := mixLaw_nonneg (show 0≤c/2 by linarith) (show c/2≤1 by linarith) hE₀ hU₀
  have hB := mixLaw_normalized (c/2) empty uniform hE hU
  have hp₀ (x : Fin k→A) : 0≤tensorMass p k x := prod_nonneg (fun i _ => hp (x i))
  have hh := mixture_entropy_concave ha ha' (tensorMass p k) (mixLaw (c/2) empty uniform)
    hp₀ hB₀ (tensor_normalized p hP k) hB
  have hnon := mul_nonneg ha (categorical_entropy_nonneg _ hB₀ hB)
  have he : (1-1/(k:ℝ))*categoricalEntropy (tensorMass p k)=((k:ℝ)-1)*categoricalEntropy p := by
    rw [tensor_entropy_additive p hP k]
    field_simp [hk₀.ne'] <;> ring
  rw [he] at hh
  unfold smoothTensor
  linarith only [hh,hnon]

/-- Every nonzero uniform atom supplies the same lower floor in the
exact smoothing mixture. -/
theorem smoothed_tensor_floor (p : A→ℝ) (k : ℕ) (c : ℝ) (uniform empty : (Fin k→A)→ℝ)
    (hk : 0<k) (hc : 0≤c) (hc' : c≤1) (hp : ∀ x,0≤p x)
    (hE : ∀ x,0≤empty x) (x : Fin k→A) :
    (c/(2*(k:ℝ)))*uniform x≤smoothTensor p k c uniform empty x := by
  have hk₀ : 0<(k:ℝ) := by exact_mod_cast hk
  have hk₁ : 1≤(k:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have ha : 0≤1/(k:ℝ) := div_nonneg zero_le_one hk₀.le
  have ha' : 1/(k:ℝ)≤1 := (div_le_one hk₀).mpr hk₁
  have h₁ : 0≤(1-1/(k:ℝ))*tensorMass p k x := mul_nonneg (sub_nonneg.mpr ha')
    (prod_nonneg (fun i _ => hp (x i)))
  have h₂ : 0≤(1/(k:ℝ))*((1-c/2)*empty x) := mul_nonneg ha (mul_nonneg (by linarith) (hE x))
  have hE' : (1/(k:ℝ))*(c/2*uniform x)=c/(2*(k:ℝ))*uniform x := by
    field_simp [hk₀.ne'] <;> left <;> ring
  unfold smoothTensor mixLaw
  rw [mul_add,hE']
  linarith only [h₁,h₂]

end
end FranklV10ShiftSmoothing
#print axioms FranklV10ShiftSmoothing.smoothed_tensor_entropy
#print axioms FranklV10ShiftSmoothing.smoothed_tensor_floor
