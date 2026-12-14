import Suite.PPTV23GrowingSeedPairs
namespace LeanSuite.PPTSlot
open scoped Matrix
noncomputable section

def seedSingletonTriple (r s t : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-2*r^2, -2*s^2, -2*t^2; r,s,t; 1,1,1]

theorem seedSingletonTriple_vandermonde (r s t : ℂ) :
    (seedSingletonTriple r s t).det=2*(s-r)*(t-r)*(t-s) := by
  rw [Matrix.det_fin_three]
  simp [seedSingletonTriple]
  ring

theorem seedSingletonTriple_det_nonzero (r s t : ℂ) (rs : r≠s) (rt : r≠t) (st : s≠t) :
    (seedSingletonTriple r s t).det≠0 := by
  rw [seedSingletonTriple_vandermonde]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm rs)))
     (sub_ne_zero.mpr (Ne.symm rt))) (sub_ne_zero.mpr (Ne.symm st))

theorem seed_pair_rate_unique (i j k l : ℕ) (ij : i<j) (kl : k<l)
    (h : 2^i+2^j=2^k+2^l) : i=k ∧ j=l := by
  have powI : Function.Injective (fun n : ℕ => (2:ℕ)^n) :=
    pow_right_injective₀ (by decide) (by decide)
  induction i generalizing j k l with
  | zero =>
    cases k with
    | zero =>
      have p : (2:ℕ)^j=2^l := Nat.add_left_cancel h
      exact ⟨rfl,powI p⟩
    | succ k =>
      cases j with
      | zero => omega
      | succ j =>
        cases l with
        | zero => omega
        | succ l => simp [pow_succ] at h; omega
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases k with
      | zero =>
        cases l with
        | zero => omega
        | succ l => simp [pow_succ] at h; omega
      | succ k =>
        cases l with
        | zero => omega
        | succ l =>
          have p : (2:ℕ)^i+2^j=2^k+2^l := by simp [pow_succ] at h; omega
          obtain ⟨rfl,rfl⟩ := ih j k l (by omega) (by omega) p
          exact ⟨rfl,rfl⟩

#print axioms seedSingletonTriple_det_nonzero
#print axioms seed_pair_rate_unique
end
end LeanSuite.PPTSlot
