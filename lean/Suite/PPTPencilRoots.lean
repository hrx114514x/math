import Suite.PPTPencilKernel
import Suite.PPTPencilIntervals
import Mathlib.Topology.Order.IntermediateValue

namespace PPTPencilRoots
open PPTPencilKernel PPTPencilData PPTPencilIntervals

noncomputable section
abbrev K := Fin 15

def loQ (i : K) : ℚ := ((endpoints[i.val]?.getD (0,0)).1 : ℚ) / (denom : ℚ)
def hiQ (i : K) : ℚ := ((endpoints[i.val]?.getD (0,0)).2 : ℚ) / (denom : ℚ)

private theorem bracket_order : ∀ i, loQ i ≤ hiQ i := by native_decide
private theorem brackets_disjoint : ∀ i j, i < j → hiQ i < loQ j := by native_decide
private theorem bracket_sign : ∀ i :
    K, (eval (loQ i) p ≤ 0 ∧ 0 ≤ eval (hiQ i) p) ∨
         (eval (hiQ i) p ≤ 0 ∧ 0 ≤ eval (loQ i) p) := by native_decide

private theorem eval_cont (p : IP) : Continuous (fun x : ℝ => eval x p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

theorem eval_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (p : IP) :
    f (eval x p) = eval (f x) p := by
  induction p with
  | nil => exact map_zero f
  | cons a p ih => simp [eval, ih]

private theorem exists_root_in_bracket (i : K) :
    ∃ x ∈ Set.Icc (loQ i : ℝ) (hiQ i : ℝ), eval x p = 0 := by
  have hab : (loQ i : ℝ) ≤ (hiQ i : ℝ) := by exact_mod_cast bracket_order i
  have hmap (q : ℚ) : eval (q : ℝ) p = (↑(eval q p : ℚ) : ℝ) :=
    (eval_map (Rat.castHom ℝ) q p).symm
  have hc := (eval_cont p).continuousOn (s := Set.Icc (loQ i : ℝ) (hiQ i : ℝ))
  rcases bracket_sign i with ⟨hL,hR⟩ | ⟨hR,hL⟩
  · have hh : 0 ∈ Set.Icc (eval (loQ i : ℝ) p) (eval (hiQ i : ℝ) p) := by
      simp only [Set.mem_Icc,hmap]; exact ⟨by exact_mod_cast hL,by exact_mod_cast hR⟩
    exact intermediate_value_Icc hab hc hh
  · have hh : 0 ∈ Set.Icc (eval (hiQ i : ℝ) p) (eval (loQ i : ℝ) p) := by
      simp only [Set.mem_Icc,hmap]; exact ⟨by exact_mod_cast hR,by exact_mod_cast hL⟩
    exact intermediate_value_Icc' hab hc hh

/-- Fifteen rigorously bracketed distinct real roots of the actual pencil
polynomial, with no analytic assumptions about numerical approximations. -/
theorem fifteen_roots : ∃ x : K → ℝ, StrictMono x ∧
    ∀ i, x i ∈ Set.Icc (loQ i : ℝ) (hiQ i : ℝ) ∧ eval (x i) p = 0 := by
  choose x hb hr using exists_root_in_bracket
  refine ⟨x,?_,fun i => ⟨hb i,hr i⟩⟩
  intro i j h
  have hsep : (hiQ i : ℝ) < (loQ j : ℝ) := by exact_mod_cast brackets_disjoint i j h
  exact (hb i).2.trans_lt (hsep.trans_le (hb j).1)

#print axioms fifteen_roots

end
end PPTPencilRoots
