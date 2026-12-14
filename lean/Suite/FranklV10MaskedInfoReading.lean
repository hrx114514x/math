import Suite.FranklV10MaskedInfoDigit

namespace FranklV10MaskedInfoReading
open FranklV10MaskedConcreteChain FranklV10MaskedInfoDigit
noncomputable section
variable {W : Type*}

theorem trace_prefix_eq {A : W→ℕ→Bool} {u v : W} {k n : ℕ}
    (hk : k≤n) (h : trace A n u=trace A n v) : trace A k u=trace A k v := by
  induction n with
  | zero => have : k=0 := Nat.eq_zero_of_le_zero hk; subst k; rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hk with rfl|hk'
    · exact h
    · exact ih (Nat.le_of_lt_succ hk') (congrArg Prod.fst h)

/-- A genuine adaptive strategy supplies only successive answers,
indices determined by the preceding answers, and the no-repeat complete
query certificate. The complete-answer decoder is derived, not assumed. -/
structure Adaptive {W : Type*} (bits : W→ℕ→Bool) (n : ℕ) where
  answer : W→ℕ→Bool
  chooseSite : (k : ℕ)→History k→ℕ
  order : W→Fin n≃Fin n
  choose_eq : ∀ w (k : Fin n),chooseSite k (trace answer k w)=order w k
  answer_eq : ∀ w (k : Fin n),answer w k=bits w (order w k)

theorem adaptive_trace_injective {bits : W→ℕ→Bool} {n : ℕ} (R : Adaptive bits n)
    {u v : W} (h : trace R.answer n u=trace R.answer n v) (i : Fin n) : bits u i=bits v i := by
  let k := (R.order u).symm i
  have hi : R.order u k=i := (R.order u).apply_symm_apply i
  have hp : trace R.answer k u=trace R.answer k v := trace_prefix_eq k.isLt.le h
  have he : R.order u k=R.order v k := by
    apply Fin.ext
    rw [← R.choose_eq u k,← R.choose_eq v k,hp]
  have hbits : R.answer u k=R.answer v k := by
    rw [← historyDigit_trace R.answer u k.isLt,← historyDigit_trace R.answer v k.isLt,h]
  rw [R.answer_eq u k,R.answer_eq v k,←he,hi] at hbits
  exact hbits

def Adaptive.toReading {bits : W→ℕ→Bool} {n : ℕ} (R : Adaptive bits n) : Reading bits n := by
  classical
  let decode := fun (a : History n) (i : ℕ) =>
    if h : ∃ w : W, trace R.answer n w=a then bits (Classical.choose h) i else false
  refine ⟨R.answer,R.chooseSite,R.order,R.choose_eq,R.answer_eq,decode,?_⟩
  intro w k
  have he : ∃ u : W, trace R.answer n u=trace R.answer n w := ⟨w,rfl⟩
  unfold decode
  rw [dif_pos he]
  exact adaptive_trace_injective R (Classical.choose_spec he) k

end
end FranklV10MaskedInfoReading
#print axioms FranklV10MaskedInfoReading.Adaptive.toReading
