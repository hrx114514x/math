import Suite.FranklV10ShiftRows

namespace FranklV10ShiftSmoothedLaw
open Finset FranklV10ShiftRows FranklV10ShiftSmoothing FranklV10ShiftTensor
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def uniformOn {A : Type*} [DecidableEq A] (S : Finset A) (x : A) : ℝ :=
  if x∈S then 1/(S.card:ℝ) else 0

theorem uniformOn_nonneg {A : Type*} [DecidableEq A] (S : Finset A) (x : A) :
    0 ≤ uniformOn S x := by unfold uniformOn; split <;> positivity

theorem uniformOn_normalized {A : Type*} [Fintype A] [DecidableEq A]
    (S : Finset A) (hS : S.Nonempty) : ∑ x, uniformOn S x = 1 := by
  unfold uniformOn
  rw [←Finset.sum_filter]
  have he : Finset.univ.filter (fun x => x∈S) = S := by ext x; simp
  rw [he]
  simp only [Finset.sum_const,nsmul_eq_mul]
  have hcard : (S.card:ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  field_simp

def actualSmoothLaw (F : Finset (Word I)) (p : Word I → ℝ) (k : ℕ) (c : ℝ) :=
  smoothTensor p k c (uniformOn (smoothedSupport F k))
    (uniformOn {zeroRows I k})

theorem actualSmoothLaw_spec (F : Finset (Word I)) (p : Word I → ℝ) (k : ℕ) (c : ℝ)
    (hk : 0<k) (hc : 0<c) (hc' : c≤1) (hp : ∀ x,0≤p x) (hP : ∑ x,p x=1)
    (hsupp : ∀ x, x∉F → p x=0) :
    (∀ x, 0≤actualSmoothLaw F p k c x) ∧ (∑ x,actualSmoothLaw F p k c x=1) ∧
    (∀ x, actualSmoothLaw F p k c x=0 ↔ x∉smoothedSupport F k) ∧
    (∀ x∈smoothedSupport F k, c/(2*(k:ℝ)*(smoothedSupport F k).card)≤actualSmoothLaw F p k c x) ∧
    (((k:ℝ)-1)*categoricalEntropy p≤categoricalEntropy (actualSmoothLaw F p k c)) := by
  let U := uniformOn (smoothedSupport F k)
  let E := uniformOn ({zeroRows I k} : Finset (Fin k→ Word I))
  have hU₀ : ∀ x,0≤U x := uniformOn_nonneg _
  have hE₀ : ∀ x,0≤E x := uniformOn_nonneg _
  have hU : ∑ x,U x=1 := uniformOn_normalized _ ⟨zeroRows I k,Finset.mem_insert_self _ _⟩
  have hE : ∑ x,E x=1 := uniformOn_normalized _ ⟨zeroRows I k,by simp⟩
  have hk₀ : 0<(k:ℝ) := by exact_mod_cast hk
  have hk₁ : 1≤(k:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  have hcard : 0<((smoothedSupport F k).card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show (smoothedSupport F k).Nonempty from ⟨_,Finset.mem_insert_self _ _⟩)
  have hf (x) (hx : x∈smoothedSupport F k) :
      c/(2*(k:ℝ)*(smoothedSupport F k).card)≤actualSmoothLaw F p k c x := by
    have hh := smoothed_tensor_floor p k c U E hk hc.le hc' hp hE₀ x
    have he : U x = 1/((smoothedSupport F k).card:ℝ) := if_pos hx
    rw [he] at hh
    convert hh using 1
    field_simp [hk₀.ne',hcard.ne']
  refine ⟨?_,?_,?_,hf,smoothed_tensor_entropy p k c U E hk hc.le hc' hp hP hU₀ hU hE₀ hE⟩
  · exact mixLaw_nonneg (by positivity) ((div_le_one hk₀).mpr hk₁)
      (fun x => prod_nonneg (fun i _ => hp (x i)))
      (mixLaw_nonneg (by positivity) (by linarith) hE₀ hU₀)
  · exact mixLaw_normalized _ _ _ (tensor_normalized p hP k) (mixLaw_normalized _ _ _ hE hU)
  · intro x
    constructor
    · intro hz hx
      have hh := hf x hx
      rw [hz] at hh
      exact (not_le.mpr (div_pos hc (by positivity))) hh
    · intro hx
      have hxF : x ∉ baseRows F k := fun h => hx (Finset.mem_insert_of_mem h)
      have hxE : x ≠ zeroRows I k := fun h => hx (Finset.mem_insert.mpr (Or.inl h))
      simp [actualSmoothLaw,smoothTensor,mixLaw,uniformOn,hx,hxE,tensor_zero_off_baseRows F k p hsupp x hxF]

end
end FranklV10ShiftSmoothedLaw
#print axioms FranklV10ShiftSmoothedLaw.actualSmoothLaw_spec
