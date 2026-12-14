import Suite.FranklV10ShiftSmoothedLaw
import Suite.FranklV10ShiftMarkers
import Suite.FranklV10ThreeCopyMixture

namespace FranklV10ShiftSmoothRates
open Finset FranklV10ShiftRows FranklV10ShiftSmoothing FranklV10ShiftSmoothedLaw
open FranklV10ShiftTensor FranklV10ShiftMarkers FranklV10ThreeCopyMixture
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def rate {A : Type*} [Fintype A] (p : A→ℝ) (f : A→Bool) : ℝ := ∑ x, if f x then p x else 0

theorem rate_mix {A : Type*} [Fintype A] (a : ℝ) (p q : A→ℝ) (f : A→Bool) :
    rate (mixLaw a p q) f = (1-a)*rate p f+a*rate q f := by
  unfold rate
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases h : f x <;> simp [mixLaw,h]

theorem rate_bounds {A : Type*} [Fintype A] (p : A→ℝ) (f : A→Bool)
    (hp : ∀ x,0≤p x) (hP : ∑ x,p x=1) :
    0≤rate p f ∧ rate p f≤1 := by
  unfold rate
  refine ⟨sum_nonneg (fun x _ => by split <;> simp_all),?_⟩
  rw [←hP]
  exact sum_le_sum (fun x _ => by split <;> simp_all)

theorem tensor_rate (p : Word I→ℝ) (hP : ∑ x,p x=1) {k : ℕ} (r : Fin k) (i : I) :
    rate (tensorMass p k) (fun x => x r i) = rate p (fun x => x i) := by
  simp only [rate]
  calc
    _ = ∑ y : Word I, ∑ x ∈ Finset.univ.filter (fun x : Fin k→Word I => x r=y),
        if x r i then tensorMass p k x else 0 := by
          symm
          exact sum_fiberwise_of_maps_to (g := fun x : Fin k→Word I => x r)
            (by intro _ _; simp) (fun x => if x r i then tensorMass p k x else 0)
    _ = _ := by
      apply sum_congr rfl
      intro y _
      by_cases hy : y i = true
      · rw [if_pos hy,←tensor_fixed_coordinate p hP r y]
        apply sum_congr rfl
        intro x hx
        rw [if_pos]
        simpa [(Finset.mem_filter.mp hx).2] using hy
      · rw [if_neg hy]
        apply sum_eq_zero
        intro x hx
        apply if_neg
        simpa [(Finset.mem_filter.mp hx).2] using hy

theorem empty_rate (k : ℕ) (r : Fin k) (i : I) :
    rate (uniformOn ({zeroRows I k} : Finset (Fin k→Word I))) (fun x => x r i)=0 := by
  unfold rate
  apply sum_eq_zero
  intro x _
  by_cases hx : x = zeroRows I k
  · simp [hx,zeroRows]
  · simp [uniformOn,hx]

def permRows (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k → Word I) :=
  { toFun := fun x r => x (σ r)
    invFun := fun x r => x (σ.symm r)
    left_inv := by intro x; funext r; simp
    right_inv := by intro x; funext r; simp }

theorem permRows_mem (F : Finset (Word I)) (σ : Equiv.Perm (Fin k)) (x : Fin k→Word I) :
    permRows σ x ∈ smoothedSupport F k ↔ x ∈ smoothedSupport F k := by
  unfold smoothedSupport
  simp only [Finset.mem_insert,baseRows,Finset.mem_filter,Finset.mem_univ,true_and]
  have h₁ : permRows σ x = zeroRows I k ↔ x = zeroRows I k := by
    change permRows σ x = permRows σ (zeroRows I k) ↔ _
    exact (permRows σ).injective.eq_iff
  have h₂ : (∀ r, permRows σ x r ∈ F) ↔ ∀ r, x r∈F := by
    change (∀r, x (σ r)∈F) ↔ _
    exact (σ.surjective.forall (p := fun r => x r∈F)).symm
  rw [h₁,h₂]

theorem uniform_row_rate_same (F : Finset (Word I)) (r s : Fin k) (i : I) :
    rate (uniformOn (smoothedSupport F k)) (fun x => x r i)
      = rate (uniformOn (smoothedSupport F k)) (fun x => x s i) := by
  let σ := Equiv.swap s r
  unfold rate
  rw [← Equiv.sum_comp (permRows σ) (fun x : Fin k → Word I =>
    if x s i then uniformOn (smoothedSupport F k) x else 0)]
  apply sum_congr rfl
  intro x _
  change (if x r i then _ else _) = (if x (σ s) i then _ else _)
  have hs : σ s = r := Equiv.swap_apply_left s r
  rw [hs]
  unfold uniformOn
  simp only [permRows_mem]

theorem actual_smooth_rate_formula (F : Finset (Word I)) (p : Word I→ℝ)
    (hP : ∑ x,p x=1) {k : ℕ} (hk : 0<k) (c : ℝ) (r s : Fin k) (i : I) :
    rate (actualSmoothLaw F p k c) (fun x => x r i) =
      (1-1/(k:ℝ))*rate p (fun x => x i) +
      (c/(2*(k:ℝ)))*rate (uniformOn (smoothedSupport F k)) (fun x => x s i) := by
  unfold actualSmoothLaw smoothTensor
  rw [rate_mix,rate_mix,tensor_rate p hP,empty_rate,uniform_row_rate_same F r s]
  have hk' : (k:ℝ) ≠0 := by exact_mod_cast hk.ne'
  field_simp [hk'] <;> ring

theorem actual_smooth_rate_slack (F : Finset (Word I)) (p : Word I→ℝ)
    (hp : ∀ x,0≤p x) (hP : ∑ x,p x=1) {k : ℕ} (hk : 0<k)
    (c : ℝ) (hc : 0≤c) (r : Fin k) (i : I)
    (hcap : rate p (fun x => x i)≤c) :
    let q := rate (actualSmoothLaw F p k c) (fun x => x r i)
    0≤q ∧ q≤c-c/(2*(k:ℝ)) := by
  dsimp only
  rw [actual_smooth_rate_formula F p hP hk c r r i]
  have hU := rate_bounds (uniformOn (smoothedSupport F k)) (fun x => x r i)
    (uniformOn_nonneg _) (uniformOn_normalized _ ⟨zeroRows I k,Finset.mem_insert_self _ _⟩)
  exact regularize_slack hc (rate_bounds p (fun x => x i) hp hP).1 hcap hU.1 hU.2
    (by exact_mod_cast Nat.succ_le_of_lt hk)

end
end FranklV10ShiftSmoothRates
#print axioms FranklV10ShiftSmoothRates.actual_smooth_rate_formula
#print axioms FranklV10ShiftSmoothRates.actual_smooth_rate_slack
