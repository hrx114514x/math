import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic
open Polynomial
namespace PPTRank
variable {K : Type*} [Field K]
open scoped Polynomial

/-- Polynomial part of three-by-n.tex, Lemma (local added coordinate).
Once the pencil basis and the k+2 distinct occupied neighbor directions
are established, these degree and evaluation conditions force a single
affine multiplier. The scalar algebra is valid over every field. -/
theorem affine_multiplier {k : ℕ} (hk : 1 ≤ k) (h : ℕ → K[X])
    (S : Finset K) (hS : k + 2 ≤ S.card)
    (hdeg : ∀ l < k, (h l).natDegree ≤ k)
    (heval : ∀ t ∈ S, ∀ l, l + 1 < k →
      (h (l+1)).eval t = t * (h l).eval t) :
    ∃ a b : K, ∀ l < k, h l = X ^ l * (C a * X + C b) := by
  classical
  have hrec (l : ℕ) (hl : l+1 < k) : h (l+1) = X * h l := by
    let p := h (l+1) - X * h l
    by_contra hn
    have hn' : p ≠ 0 := fun hz => hn (sub_eq_zero.mp hz)
    have ledeg : p.natDegree ≤ k+1 := by
      change (h (l+1) - X * h l).natDegree ≤ k+1
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (hdeg _ hl).trans (by omega)
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_X]
        have hd := hdeg l (by omega)
        omega
    have incl : S ⊆ p.roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, mem_roots hn']
      change p.eval t = 0
      simp [p, heval t ht l hl]
    have hc := (Finset.card_le_card incl).trans
      ((Multiset.toFinset_card_le p.roots).trans (card_roots' p))
    omega
  have form (l : ℕ) (hl : l < k) : h l = X^l * h 0 := by
    induction l with
    | zero => simp
    | succ j ih =>
        rw [hrec j hl, ih (by omega), pow_succ', mul_assoc]
  have deg0 : (h 0).natDegree ≤ 1 := by
    by_cases hz : h 0 = 0
    · simp [hz]
    · have hlast := hdeg (k-1) (by omega)
      rw [form (k-1) (by omega), natDegree_X_pow_mul (k-1) hz] at hlast
      omega
  obtain ⟨a,b,hab⟩ := exists_eq_X_add_C_of_natDegree_le_one deg0
  exact ⟨a,b,fun l hl => (form l hl).trans (by rw [hab])⟩
#print axioms affine_multiplier

/-- The full linear-algebra interpolation inference in the local added
coordinate argument. The normalized pencil and the zero constraints at
neighbors are explicit inputs; all maps on the fiber are genuine linear maps. -/
theorem map_in_pencil_of_neighbor_values {B E : Type*}
    [AddCommGroup B] [Module K B] [AddCommGroup E] [Module K E]
    {k : ℕ} (hk : 1 ≤ k) (e : Basis (Fin k) K B)
    (f : E →ₗ[K] K[X]) (hf : Function.Injective f)
    (U V D : B →ₗ[K] E) (S : Finset K) (hS : k + 2 ≤ S.card)
    (hv : ∀ i : Fin k, f (V (e i)) = X ^ i.val)
    (hu : ∀ i : Fin k, f (U (e i)) = - X * f (V (e i)))
    (hdeg : ∀ i : Fin k, (f (D (e i))).natDegree ≤ k)
    (hneighbor : ∀ t ∈ S, ∃ c : K, ∀ i : Fin k, (f (D (e i))).eval t = c * t ^ i.val) :
    ∃ a b : K, D = a • U + b • V := by
  classical
  let h : ℕ → K[X] := fun l => if hl : l < k then f (D (e ⟨l,hl⟩)) else 0
  have bound (l : ℕ) (hl : l < k) : (h l).natDegree ≤ k := by
    simpa only [h,dif_pos hl] using hdeg ⟨l,hl⟩
  have step (t : K) (ht : t ∈ S) (l : ℕ) (hl : l+1 < k) :
      (h (l+1)).eval t = t * (h l).eval t := by
    have hl' : l < k := by omega
    obtain ⟨c,hc⟩ := hneighbor t ht
    simp only [h,dif_pos hl,dif_pos hl',hc]
    rw [pow_succ]
    ring
  obtain ⟨a,b,hab⟩ := affine_multiplier hk h S hS bound step
  refine ⟨-a,b,e.ext fun i => hf ?_⟩
  have hh : f (D (e i)) = X ^ i.val * (C a * X + C b) := by
    simpa only [h,dif_pos i.isLt] using hab i.val i.isLt
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    Polynomial.smul_eq_C_mul, hu, hv, hh, map_neg]
  ring
#print axioms map_in_pencil_of_neighbor_values
end PPTRank
