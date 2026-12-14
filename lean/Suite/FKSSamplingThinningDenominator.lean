import Suite.SamplingDyadic
import Suite.SamplingTickets

namespace LeanSuite.SamplingThinning
set_option maxHeartbeats 2200000
noncomputable section
variable {E : Type*} [DecidableEq E]

/-- Representation on a fixed denominator grid; reductions to lowest
terms are irrelevant to the exact thinning operations. -/
def denominatorGrid (D : ℕ) (u : ℚ) : Prop :=
  ∃ z : ℤ, u * (D:ℚ) = (z:ℚ)

theorem denominatorGrid_zero (D : ℕ) : denominatorGrid D 0 := ⟨0,by simp⟩

theorem denominatorGrid_add {D : ℕ} {u v : ℚ}
    (hu : denominatorGrid D u) (hv : denominatorGrid D v) : denominatorGrid D (u+v) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  exact ⟨a+b,by rw [add_mul,ha,hb,Int.cast_add]⟩

theorem denominatorGrid_sub {D : ℕ} {u v : ℚ}
    (hu : denominatorGrid D u) (hv : denominatorGrid D v) : denominatorGrid D (u-v) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  exact ⟨a-b,by rw [sub_mul,ha,hb,Int.cast_sub]⟩

theorem denominatorGrid_multiple {D A : ℕ} {u : ℚ}
    (hD : D∣A) (hu : denominatorGrid D u) : denominatorGrid A u := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,rfl⟩ := hD
  refine ⟨a*(b:ℤ),?_⟩
  rw [Nat.cast_mul,← mul_assoc,ha,Int.cast_mul,Int.cast_natCast]

theorem denominatorGrid_dyadic {i : ℕ} {u : ℚ}
    (hu : dyadic i u) : denominatorGrid (2^i) u := by
  obtain ⟨z,rfl⟩ := hu
  refine ⟨z,?_⟩
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← mul_pow]
  norm_num

theorem denominatorGrid_marginal (D : ℕ) (e : E) (L : List (Atom E))
    (hL : ∀ p∈L,denominatorGrid D p.1) : denominatorGrid D (marginal e L) := by
  induction L with
  | nil => exact denominatorGrid_zero D
  | cons p L ih =>
    apply denominatorGrid_add _ (ih (fun a ha=>hL a (List.mem_cons_of_mem _ ha)))
    by_cases h : e∈p.2
    · simpa only [if_pos h] using hL p (List.mem_cons_self ..)
    · simpa only [if_neg h] using denominatorGrid_zero D

/-- Actual executable thinning adds no new prime factors or denominator
power when the atom masses and removal amount share a grid. -/
theorem denominatorGrid_thin (D : ℕ) (e : E) (L : List (Atom E)) (u : ℚ)
    (hL : ∀ p∈L,denominatorGrid D p.1) (hu : denominatorGrid D u) :
    ∀ p∈thin e L u,denominatorGrid D p.1 := by
  induction L generalizing u with
  | nil => simp [thin]
  | cons a L ih =>
    have hh := hL a (List.mem_cons_self ..)
    have ht (p : Atom E) (hp : p∈L) := hL p (List.mem_cons_of_mem _ hp)
    by_cases he : e∈a.2
    · by_cases hcut : u≤a.1
      · simp only [thin,if_pos he,if_pos hcut]
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact denominatorGrid_sub hh hu
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact hu
          · exact ht p hp
      · simp only [thin,if_pos he,if_neg hcut]
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hh
        · exact ih (u-a.1) ht (denominatorGrid_sub hu hh) p hp
    · simp only [thin,if_neg he]
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hh
      · exact ih u ht hu p hp

theorem denominatorGrid_thinMany (D : ℕ) (y : E→ℚ) (labels : List E) (L : List (Atom E))
    (hL : ∀ p∈L,denominatorGrid D p.1) (hy : ∀ e∈labels,denominatorGrid D (y e)) :
    ∀ p∈thinMany y labels L,denominatorGrid D p.1 := by
  induction labels generalizing L with
  | nil => exact hL
  | cons e es ih =>
    simp only [thinMany]
    exact ih _ (denominatorGrid_thin D e L _ hL
      (denominatorGrid_sub (denominatorGrid_marginal D e L hL) (hy e (List.mem_cons_self ..))))
      (fun f hf=>hy f (List.mem_cons_of_mem _ hf))

#print axioms denominatorGrid_thinMany
end
end LeanSuite.SamplingThinning
