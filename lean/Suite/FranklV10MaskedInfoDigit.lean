import Suite.FranklV10MaskedConcreteChain

namespace FranklV10MaskedInfoDigit
open FranklV10MaskedConcreteChain
noncomputable section

/-- Exact coordinate decoder for the actual recursive history encoding. -/
def historyDigit : (n : ℕ)→History n→ℕ→Bool
  | 0, _, _ => false
  | n+1, h, k => if k=n then h.2 else historyDigit n h.1 k

theorem historyDigit_trace {W : Type*} (bits : W→ℕ→Bool) (w : W)
    {k n : ℕ} (hk : k<n) : historyDigit n (trace bits n w) k=bits w k := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (if k=n then bits w n else historyDigit n (trace bits n w) k)=bits w k
    by_cases he : k=n
    · simp [he]
    · rw [if_neg he]
      exact ih (by omega)

/-- An adaptive reading strategy carries the answer history, the chosen
index, a per-word exact permutation, and a decoder from complete answers.
The fields are concrete, so no assumption of independence across input
coordinates is introduced. -/
structure Reading {W : Type*} (bits : W→ℕ→Bool) (n : ℕ) where
  answer : W→ℕ→Bool
  chooseSite : (k : ℕ)→History k→ℕ
  order : W→Fin n≃Fin n
  choose_eq : ∀ w (k : Fin n),chooseSite k (trace answer k w)=order w k
  answer_eq : ∀ w (k : Fin n),answer w k=bits w (order w k)
  decode : History n→ℕ→Bool
  decode_eq : ∀ w (k : Fin n),decode (trace answer n w) k=bits w k

end
end FranklV10MaskedInfoDigit
#print axioms FranklV10MaskedInfoDigit.historyDigit_trace
