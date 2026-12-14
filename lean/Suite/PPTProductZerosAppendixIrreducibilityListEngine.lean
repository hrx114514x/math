import Suite.PPTProductZerosAppendixModularListReflection
import Suite.PPTProductZerosAppendixFiniteFieldIrreducibilityCriterion

open Polynomial
namespace LeanSuite.PPTSlot
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

section Ring
variable {R : Type} [CommRing R]

def appendixListPow (a : List R) : ℕ → List R
  | 0 => [1]
  | n+1 => appendixListMul (appendixListPow a n) a

theorem appendix_list_pow_sound (a : List R) (n : ℕ) :
    appendixListPoly (appendixListPow a n) = (appendixListPoly a)^n := by
  induction n with
  | zero => simp [appendixListPow,appendixListPoly]
  | succ n ih => rw [appendixListPow,appendix_list_mul_sound,ih,pow_succ]

def appendixListTrim [DecidableEq R] : List R → List R
  | [] => []
  | a::l =>
    let b := appendixListTrim l
    if a=0 ∧ b=[] then [] else a::b

theorem appendix_trim_sound [DecidableEq R] (a : List R) :
    appendixListPoly (appendixListTrim a) = appendixListPoly a := by
  induction a with
  | nil => rfl
  | cons r l ih =>
    change appendixListPoly (if r=0 ∧ appendixListTrim l=[] then [] else r::appendixListTrim l) = _
    split
    · rename_i e
      rw [e.2] at ih
      simp [appendixListPoly,e.1,← ih]
    · simp [appendixListPoly, ih]

def appendixListMinus (a b : List R) : List R := appendixListAdd a (b.map (- ·))

theorem appendix_list_minus_sound (a b : List R) :
    appendixListPoly (appendixListMinus a b) = appendixListPoly a - appendixListPoly b := by
  rw [appendixListMinus,appendix_list_add_sound,sub_eq_add_neg]
  congr 1
  induction b with
  | nil => simp [appendixListPoly]
  | cons x xs ih =>
    simp only [List.map_cons,appendixListPoly,map_neg,ih]
    ring

/-- A candidate quotient generator only; the subsequent certificate equation
is checked independently and is what is used in the proof. -/
def appendixQuotientAux [DecidableEq R] (g : List R) : ℕ → List R → List R
  | 0, _ => []
  | n+1, a =>
    if g.length ≤ a.length then
      let s := g.map (fun x => a.getLast?.getD 0 * x)
      let k := a.length-g.length
      let b := appendixListTrim (appendixListMinus a (List.replicate k 0 ++ s))
      appendixListAdd (List.replicate k 0 ++ [a.getLast?.getD 0]) (appendixQuotientAux g n b)
    else []

def appendixListCandidateQuotient [DecidableEq R] (a g : List R) : List R :=
  appendixQuotientAux g a.length (appendixListTrim a)
end Ring

private theorem appendix_frobenius_remainder {q : ℕ} (f : (ZMod q)[X])
    (r : ℕ → (ZMod q)[X]) (h0 : r 0 = X)
    (m : ℕ) (step : ∀ n < m, f ∣ r n ^ q - r (n+1)) (n : ℕ) (hn : n ≤ m) :
    f ∣ X^(q^n) - r n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have a := (ih (by omega)).trans (sub_dvd_pow_sub_pow (X^(q^n)) (r n) q)
    have b := step n (by omega)
    rw [pow_succ, pow_mul]
    have e : (X^(q^n))^q - r (n+1) =
        ((X^(q^n))^q - (r n)^q) + ((r n)^q - r (n+1)) := by ring
    rw [e]
    exact dvd_add a b

/-- Independent computation of a chain of modular powers and coprimality
certificates gives irreducibility through the small-factor criterion. -/
theorem appendix_irreducible_of_checked_lists {q : ℕ} [Fact q.Prime]
    (a : List (ZMod q)) (r u v : ℕ → List (ZMod q)) (m : ℕ)
    (hd : 0 < (appendixListPoly a).natDegree)
    (hm : (appendixListPoly a).natDegree / 2 ≤ m)
    (r0 : r 0 = [0,1])
    (step : ∀ n : Fin m,
       let b := appendixListPow (r n.val) q
       let w := appendixListCandidateQuotient b a
       appendixListTrim (appendixListAdd (r (n.val+1)) (appendixListMul a w)) =
          appendixListTrim b)
    (test : ∀ n : Fin m,
       appendixListTrim (appendixListAdd (appendixListMul (u n.val) a)
         (appendixListMul (v n.val) (appendixListMinus (r (n.val+1)) [0,1]))) = [1]) :
    Irreducible (appendixListPoly a) := by
  let f := appendixListPoly a
  let R (n : ℕ) := appendixListPoly (r n)
  have hR : R 0 = X := by simp [R,r0,appendixListPoly]
  have hS (n : ℕ) (hn : n < m) : f ∣ R n ^ q - R (n+1) := by
    have h := congrArg appendixListPoly (step ⟨n,hn⟩)
    simp only [appendix_trim_sound,appendix_list_add_sound,appendix_list_mul_sound,
      appendix_list_pow_sound] at h
    refine ⟨appendixListPoly (appendixListCandidateQuotient (appendixListPow (r n) q) a),?_⟩
    change _ - _ = _
    rw [← h]
    ring
  apply appendix_irreducible_of_small_frobenius_coprime f hd
  intro n hn hnm
  have hh : n ≤ m := hnm.trans hm
  have hdvd := appendix_frobenius_remainder f R hR m hS n hh
  obtain ⟨c,hc⟩ := hdvd
  have hs := congrArg appendixListPoly (test ⟨n-1,by omega⟩)
  have ei : n-1+1=n := by omega
  simp only [appendix_trim_sound,appendix_list_add_sound,appendix_list_mul_sound,
    appendix_list_minus_sound,appendixListPoly,map_zero,zero_add,mul_zero,map_one,one_mul,
    mul_one,add_zero,ei] at hs
  have cp : IsCoprime f (R n-X) := ⟨_,_,hs⟩
  have e : X^(q^n)-X = R n-X+f*c := by
    linear_combination hc
  rw [e]
  exact cp.add_mul_left_right c

#print axioms appendix_irreducible_of_checked_lists
end LeanSuite.PPTSlot

