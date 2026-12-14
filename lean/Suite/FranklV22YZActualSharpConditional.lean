import Suite.FranklV22YZEndpointSharpActual
namespace FranklV22YZActualSharpConditional
open Real Finset
open FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual
open scoped BigOperators
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
noncomputable def conditionalKL (f : A→B) (p q : A→ℝ) : ℝ :=
  ∑ i,p i*(log (p i/push f p (f i))-log (q i/push f q (f i)))
theorem conditionalKL_chain (f : A→B) (p q : A→ℝ) (hp : ∀ i,0≤p i)
    (hq : ∀ i,0≤q i) (hs : ∀ i,0<p i→0<q i) :
    conditionalKL f p q = KL p q-KL (push f p) (push f q) := by
  have T (i : A) : p i*(log (p i/push f p (f i))-log (q i/push f q (f i))) =
      p i*(log (p i)-log (q i))-p i*(log (push f p (f i))-log (push f q (f i))) := by
    rcases eq_or_lt_of_le (hp i) with E|E
    · simp [←E]
    · have P : 0<push f p (f i) := E.trans_le (single_le_sum (fun j _=>hp j) (by simp))
      have Q : 0<push f q (f i) := (hs i E).trans_le (single_le_sum (fun j _=>hq j) (by simp))
      rw [log_div E.ne' P.ne',log_div (hs i E).ne' Q.ne']
      ring
  unfold conditionalKL KL
  simp_rw [T]
  rw [sum_sub_distrib]
  have H := push_exp f p (fun b=>log (push f p b)-log (push f q b))
  exact congrArg (fun x : ℝ=> (∑ i,p i*(log (p i)-log (q i)))-x) H.symm

theorem actual_rawR_matches_conditional (p q : AB→ℝ)
    (hp : ∀ i,0≤p i) (hq : ∀ i,0≤q i) (hS : ∀ i,0<p i→0<q i) :
    rawR p q = 2*conditionalKL U p q
      -conditionalKL Prod.fst (push J₁ p) (push J₁ q)
      -conditionalKL Prod.fst (push J₂ p) (push J₂ q)
      +KL (push F p) (push F q)+KL (push S p) (push S q) := by
  rw [conditionalKL_chain U p q hp hq hS]
  rw [conditionalKL_chain Prod.fst _ _ (push_nonneg J₁ p hp) (push_nonneg J₁ q hq)
    (push_supported J₁ p q hp hq hS)]
  rw [conditionalKL_chain Prod.fst _ _ (push_nonneg J₂ p hp) (push_nonneg J₂ q hq)
    (push_supported J₂ p q hp hq hS)]
  simp only [push_comp]
  change rawR p q =
    2*(KL p q-KL (push U p) (push U q))-
      (KL (push J₁ p) (push J₁ q)-KL (push U p) (push U q))-
      (KL (push J₂ p) (push J₂ q)-KL (push U p) (push U q))+
      KL (push F p) (push F q)+KL (push S p) (push S q)
  unfold rawR
  ring
#print axioms conditionalKL_chain
#print axioms actual_rawR_matches_conditional
end FranklV22YZActualSharpConditional
