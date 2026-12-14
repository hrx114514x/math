import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
namespace PPTRank

/-- Iterates the consecutive maps between the actual different twists. -/
def consecutiveTwistIteration {H : ℕ→Type*} (T : ∀ n,H n→H (n+1)) :
    (n : ℕ)→H 0→H n
  | 0, x => x
  | n+1, x => T n (consecutiveTwistIteration T n x)

/-- A filtration-preserving map whose associated graded map is zero
strictly increases the index. The projection-kernel condition states
precisely when the class of a filtered element vanishes. -/
theorem strict_filtration_from_zero_associated_graded
    {H : ℕ→Type*} {Q : ℕ→ℕ→Type*} [∀ n j,Zero (Q n j)]
    (T : ∀ n,H n→H (n+1)) (F : ∀ n,ℕ→Set (H n))
    (π : ∀ n j,H n→Q n j)
    (preserves : ∀ n j x, x∈F n j→T n x∈F (n+1) j)
    (detects : ∀ n j x, x∈F n j→(π n j x=0 ↔ x∈F n (j+1)))
    (zeroGraded : ∀ n j x, x∈F n j→π (n+1) j (T n x)=0) :
    ∀ n j x, x∈F n j→T n x∈F (n+1) (j+1) := by
  intro n j x hx
  exact (detects (n+1) j (T n x) (preserves n j x hx)).mp (zeroGraded n j x hx)

/-- A strict increase of the filtration index at each twist annihilates
elements after the last nonzero filtration index, also for varying spaces. -/
theorem consecutive_twist_iteration_zero_of_strict_filtration
    {H : ℕ→Type*} [∀ n,Zero (H n)]
    (T : ∀ n,H n→H (n+1)) (F : ∀ n,ℕ→Set (H n))
    (exhausts : F 0 0=⊤) (L : ℕ) (ends : F L L⊆{0})
    (raises : ∀ n j x, x∈F n j→T n x∈F (n+1) (j+1)) (x : H 0) :
    consecutiveTwistIteration T L x=0 := by
  have h (n : ℕ) : consecutiveTwistIteration T n x∈F n n := by
    induction n with
    | zero =>
      rw [exhausts]
      trivial
    | succ n ih => exact raises n n _ ih
  exact ends (h L)

/-- The finite filtration and a nonzero compatible ambient twist sequence
contradict each other. This is the exact two-filtration terminal step, with
the geometric maps and filtration supplied explicitly. -/
theorem consecutive_twist_filtration_contradicts_injective_ambient_sections
    {H V : ℕ→Type*} [∀ n,Zero (H n)] [∀ n,Zero (V n)]
    (T : ∀ n,H n→H (n+1)) (F : ∀ n,ℕ→Set (H n))
    (exhausts : F 0 0=⊤) (L : ℕ) (ends : F L L⊆{0})
    (raises : ∀ n j x, x∈F n j→T n x∈F (n+1) (j+1))
    (ι : ∀ n,V n→H n) (preservesZero : ι L 0=0) (inj : Function.Injective (ι L))
    (a : ∀ n,V n) (naturality : ∀ n,T n (ι n (a n))=ι (n+1) (a (n+1)))
    (nonzero : a L≠0) : False := by
  have h (n : ℕ) : consecutiveTwistIteration T n (ι 0 (a 0))=ι n (a n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change T n (consecutiveTwistIteration T n (ι 0 (a 0)))=_
      rw [ih,naturality]
  have hz := consecutive_twist_iteration_zero_of_strict_filtration T F exhausts L ends raises (ι 0 (a 0))
  rw [h L,←preservesZero] at hz
  exact nonzero (inj hz)

/-- In the Koszul-term filtration for twists t<b, negative column -j
cannot carry a term of total degree -1. The premises are precisely the
weakened projective-line-bundle cohomology/Künneth nonvanishing ranges. -/
theorem segre_koszul_negative_column_excludes_total_degree_neg_one
    (m b t j p q : ℕ) (hm : 1≤m) (hb : 1≤b)
    (ht : t<b) (hj : 1≤j) (hd : j≤m+b-2)
    (first : (p=0 ∧ j≤t) ∨ p=m-1)
    (second : (q=0 ∧ j=0) ∨ (q=b-1 ∧ b≤j)) :
    j≤p+q := by
  rcases second with h|h
  · omega
  rcases first with f|f
  · omega
  · omega

/-- On the other filtration, the sheaf complex has supported homology only
in columns -j with j< b-1. Thus total degree zero has no filtration piece
at index b-1 or beyond. -/
theorem segre_koszul_total_zero_filtration_index
    (b k p j : ℕ) (hk : k<b) (hj : j+1≤k) (total : p=j) :
    p<b-1 := by omega

#print axioms strict_filtration_from_zero_associated_graded
#print axioms consecutive_twist_iteration_zero_of_strict_filtration
#print axioms consecutive_twist_filtration_contradicts_injective_ambient_sections
#print axioms segre_koszul_negative_column_excludes_total_degree_neg_one
#print axioms segre_koszul_total_zero_filtration_index
end PPTRank
