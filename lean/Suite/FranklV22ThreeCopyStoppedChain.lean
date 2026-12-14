import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
open scoped BigOperators
namespace FranklV22ThreeCopyStoppedChain
noncomputable def term (p q : ℝ) : ℝ := p * Real.log (p/q)
theorem term_product (p q a b : ℝ)
    (hq : p ≠ 0 → q ≠ 0) (hb : p*a ≠ 0 → b ≠ 0) :
    term (p*a) (q*b) = a*term p q + p*term a b := by
  by_cases hp : p = 0
  · simp [hp, term]
  by_cases ha : a = 0
  · simp [ha, term]
  have hq' := hq hp
  have hb' := hb (mul_ne_zero hp ha)
  have he : p*a/(q*b) = (p/q)*(a/b) := by ring
  rw [term, he, Real.log_mul (div_ne_zero hp hq') (div_ne_zero ha hb')]
  unfold term
  ring
theorem conditional_kl_chain {A B : Type*} [Fintype A] [Fintype B]
    (p q : A → ℝ) (u v : A → B → ℝ) (hn : ∀ i, ∑ j, u i j = 1)
    (hq : ∀ i, p i ≠ 0 → q i ≠ 0) (hv : ∀ i j, p i*u i j ≠ 0 → v i j ≠ 0) :
    (∑ i, ∑ j, term (p i*u i j) (q i*v i j)) =
      (∑ i, term (p i) (q i)) + ∑ i, p i * ∑ j, term (u i j) (v i j) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [term_product (p i) (q i) _ _ (hq i) (hv i _)]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hn i, one_mul, Finset.mul_sum]
theorem stopped_bit_decomposition (p q a b c d : ℝ)
    (h₀ : 1-p ≠ 0 → 1-q ≠ 0) (h₁ : p ≠ 0 → q ≠ 0)
    (h00 : (1-p)*(1-a) ≠ 0 → 1-b ≠ 0) (h01 : (1-p)*a ≠ 0 → b ≠ 0)
    (h10 : p*(1-c) ≠ 0 → 1-d ≠ 0) (h11 : p*c ≠ 0 → d ≠ 0) :
    term ((1-p)*(1-a)) ((1-q)*(1-b)) + term ((1-p)*a) ((1-q)*b) +
      term (p*(1-c)) (q*(1-d)) + term (p*c) (q*d) =
    (term (1-p) (1-q) + term (p*(1-c)) (q*(1-d)) + term (p*c) (q*d)) +
      (1-p)*(term (1-a) (1-b) + term a b) := by
  rw [term_product (1-p) (1-q) (1-a) (1-b) h₀ h00,
      term_product (1-p) (1-q) a b h₀ h01]
  ring
inductive RevealTree where
  | leaf
  | branch (p q : ℝ) (no yes : RevealTree)
noncomputable def paths : RevealTree → List (ℝ×ℝ)
  | .leaf => [(1,1)]
  | .branch p q l r =>
    (paths l).map (fun z => ((1-p)*z.1,(1-q)*z.2)) ++ (paths r).map (fun z => (p*z.1,q*z.2))
def supported : RevealTree → Prop
  | .leaf => True
  | .branch p q l r => (p ≠ 0 → q ≠ 0) ∧ (1-p ≠ 0 → 1-q ≠ 0) ∧ supported l ∧ supported r
noncomputable def revealKL : RevealTree → ℝ
  | .leaf => 0
  | .branch p q l r => term (1-p) (1-q)+term p q+(1-p)*revealKL l+p*revealKL r
theorem leaf_supported (t : RevealTree) (h : supported t) (z : ℝ×ℝ) (hz : z ∈ paths t) :
    z.1 ≠ 0 → z.2 ≠ 0 := by
  induction t generalizing z with
  | leaf => simp [paths] at hz; simp [hz]
  | branch p q l r hl hr =>
    simp only [paths,List.mem_append,List.mem_map] at hz
    rcases hz with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · intro hz
      have hp : 1-p ≠ 0 := fun hn => hz (by simp [hn])
      have h1 : u.1 ≠ 0 := fun hn => hz (by simp [hn])
      exact mul_ne_zero (h.2.1 hp) (hl h.2.2.1 u hu h1)
    · intro hz
      have hp : p ≠ 0 := fun hn => hz (by simp [hn])
      have h1 : u.1 ≠ 0 := fun hn => hz (by simp [hn])
      exact mul_ne_zero (h.1 hp) (hr h.2.2.2 u hu h1)
private theorem sum_map_scale {T : Type*} (s : List T) (f : T → ℝ) (a : ℝ) :
    (s.map (fun x => a*f x)).sum = a*(s.map f).sum := by
  induction s with
  | nil => simp
  | cons x s ih => simp [ih,mul_add]
theorem path_mass (t : RevealTree) : ((paths t).map Prod.fst).sum = 1 := by
  induction t with
  | leaf => simp [paths]
  | branch p q l r hl hr =>
    simp [paths,List.sum_append,List.map_map,Function.comp_def,sum_map_scale,hl,hr]
private theorem weighted_list_chain (s : List (ℝ×ℝ)) (p q : ℝ) (hq : p ≠ 0 → q ≠ 0)
    (hs : ∀ z ∈ s, z.1 ≠ 0 → z.2 ≠ 0) :
    (s.map (fun z => term (p*z.1) (q*z.2))).sum =
    ((s.map Prod.fst).sum)*term p q + p*(s.map (fun z => term z.1 z.2)).sum := by
  induction s with
  | nil => simp
  | cons x s ih =>
    have hx : p*x.1 ≠ 0 → x.2 ≠ 0 := fun h => hs x (by simp) (fun g => h (by simp [g]))
    simp only [List.map_cons,List.sum_cons]
    rw [term_product p q x.1 x.2 hq hx, ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))]
    ring
theorem actual_tree_chain (t : RevealTree) (h : supported t) :
    ((paths t).map (fun z => term z.1 z.2)).sum = revealKL t := by
  induction t with
  | leaf => simp [paths,revealKL,term]
  | branch p q l r hl hr =>
    simp only [paths,revealKL,List.map_append,List.sum_append,List.map_map,Function.comp_def]
    rw [weighted_list_chain _ _ _ h.2.1 (fun z hz => leaf_supported l h.2.2.1 z hz),
        weighted_list_chain _ _ _ h.1 (fun z hz => leaf_supported r h.2.2.2 z hz),
        path_mass, path_mass, hl h.2.2.1, hr h.2.2.2]
    ring
end FranklV22ThreeCopyStoppedChain
#print axioms FranklV22ThreeCopyStoppedChain.conditional_kl_chain
#print axioms FranklV22ThreeCopyStoppedChain.stopped_bit_decomposition
#print axioms FranklV22ThreeCopyStoppedChain.actual_tree_chain
