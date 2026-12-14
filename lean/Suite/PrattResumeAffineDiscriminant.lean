import Suite.PrattResumeActualFormsEndpoint
import Suite.PrattResumeDiscriminantMass

namespace Pratt
open scoped BigOperators
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

def prattAffineDiscriminant (a b : J→ℕ) : ℕ :=
  (∏ i,a i)*(∏ i,∏ j ∈ (Finset.univ.erase i),
    Int.natAbs ((a i:ℤ)*b j-(a j:ℤ)*b i))

theorem prattAffineDiscriminant_pos (a b : J→ℕ) (ha : ∀ i,0<a i)
    (hd : ∀ i j,i≠j → a i*b j≠a j*b i) :
    0<prattAffineDiscriminant a b := by
  unfold prattAffineDiscriminant
  apply Nat.mul_pos (Finset.prod_pos (fun i _ => ha i))
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  have hn := hd i j (Finset.mem_erase.mp hj).1.symm
  have H : (a i:ℤ)*b j≠(a j:ℤ)*b i := by exact_mod_cast hn
  exact Int.natAbs_pos.mpr (sub_ne_zero.mpr H)

/-- The actual arithmetic hypothesis required by the affine residue sieve
    follows from excluding the prime divisors of one integral discriminant. -/
theorem prattAffineDiscriminant_good (a b : J→ℕ) (p : ℕ)
    (hp : ¬p∣prattAffineDiscriminant a b) :
    (∀ i,(a i:ZMod p)≠0) ∧
      ∀ i j,i≠j → (a i:ZMod p)*b j-(a j:ZMod p)*b i≠0 := by
  constructor
  · intro i h
    have hd : p∣a i := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h
    have H : a i ∣ ∏ i,a i := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    apply hp
    exact (hd.trans H).trans (dvd_mul_right _ _)
  · intro i j h H
    let F (i j : J) := Int.natAbs ((a i:ℤ)*b j-(a j:ℤ)*b i)
    have Hcast : (((a i:ℤ)*b j-(a j:ℤ)*b i:ℤ):ZMod p)=0 := by
      push_cast
      exact H
    have Hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp Hcast
    have Hd : p ∣ F i j := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr Hdiv)
    have Hj : j ∈ (Finset.univ : Finset J).erase i :=
      Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩
    have Hdj : F i j ∣ ∏ x ∈ (Finset.univ : Finset J).erase i,F i x :=
      Finset.dvd_prod_of_mem _ Hj
    have Hdi : (∏ x ∈ (Finset.univ : Finset J).erase i,F i x) ∣
        ∏ k,∏ x ∈ (Finset.univ : Finset J).erase k,F k x :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    apply hp
    exact ((Hd.trans Hdj).trans Hdi).trans (dvd_mul_left _ _)

#print axioms prattAffineDiscriminant_pos
#print axioms prattAffineDiscriminant_good
end
end Pratt
