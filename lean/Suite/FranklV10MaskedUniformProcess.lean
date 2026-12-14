import Suite.FranklV10MaskedUniformCell
import Suite.FranklV10MaskedThresholdProbability

namespace FranklV10MaskedUniformProcess
open Set MeasureTheory FranklV10MaskedUniformThreshold FranklV10MaskedUniformCell
open FranklV10MaskedThresholdProcess FranklV10MaskedThresholdProbability
open FranklV10MaskedConcreteChain
noncomputable section

def uniformGenerate (x : (k : ℕ)→History k→ℝ) (b : ℕ→ℝ) :
    (k : ℕ)→(Fin k→ℝ)→History k×History k
  | 0, _ => ((),())
  | k+1, U =>
    let h := uniformGenerate x b k (fun i => U i.castSucc)
    ((h.1,decide (U (Fin.last k)≤x k h.1)),(h.2,decide (U (Fin.last k)≤b k)))

def candidateCells (x : (k : ℕ)→History k→ℝ) (b : ℕ→ℝ) :
    (k : ℕ)→History k→History k→Fin k→Set ℝ
  | 0, _, _ => fun i => Fin.elim0 i
  | k+1, u, v => Fin.lastCases (compareCell (x k u.1) (b k) u.2 v.2)
    (candidateCells x b k u.1 v.1)

theorem generate_event_is_rectangle (x : (k : ℕ)→History k→ℝ) (b : ℕ→ℝ)
    (k : ℕ) (u v : History k) :
    {U | uniformGenerate x b k U=(u,v)}=pi univ (candidateCells x b k u v) := by
  induction k with
  | zero =>
    change Unit at u v
    cases u
    cases v
    ext U
    simp [uniformGenerate]
  | succ k ih =>
    ext U
    have hp : U∈pi univ (candidateCells x b (k+1) u v) ↔
        (fun i : Fin k => U i.castSucc)∈pi univ (candidateCells x b k u.1 v.1) ∧
        U (Fin.last k)∈compareCell (x k u.1) (b k) u.2 v.2 := by
      simp only [mem_pi,mem_univ,true_implies,candidateCells]
      constructor
      · intro h
        refine ⟨?_,?_⟩
        · intro i
          simpa using h i.castSucc
        · simpa using h (Fin.last k)
      · rintro ⟨h,hl⟩ i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using hl
        · simpa using h j
    rw [hp,←ih]
    let R := uniformGenerate x b k (fun i => U i.castSucc)
    change ((R.1,decide (U (Fin.last k)≤x k R.1)),(R.2,decide (U (Fin.last k)≤b k)))=(u,v) ↔
      R=(u.1,v.1) ∧ U (Fin.last k)∈compareCell (x k u.1) (b k) u.2 v.2
    have hc (z r t : ℝ) (a c : Bool) : z∈compareCell r t a c ↔
        decide (z≤r)=a ∧ decide (z≤t)=c := by
      cases a <;> cases c <;> simp [compareCell,not_le]
    rw [hc]
    rcases u with ⟨ua,ub⟩
    rcases v with ⟨va,vb⟩
    change ((R.1,decide (U (Fin.last k)≤x k R.1)),(R.2,decide (U (Fin.last k)≤b k)))=
      ((ua,ub),(va,vb)) ↔ (R.1,R.2)=(ua,va) ∧
      (decide (U (Fin.last k)≤x k ua)=ub ∧ decide (U (Fin.last k)≤b k)=vb)
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
      exact ⟨⟨h₁,h₃⟩,by simpa only [h₁] using h₂,h₄⟩
    · rintro ⟨⟨h₁,h₃⟩,h₂,h₄⟩
      exact ⟨⟨h₁,by simpa only [h₁] using h₂⟩,h₃,h₄⟩

/-- With genuinely independent continuous uniform draws at each
step, the adaptive pair process has exactly the finite probabilities
that were computed by the sequential Markov table. -/
theorem uniform_process_actual_law (x : (k : ℕ)→History k→ℝ) (b : ℕ→ℝ)
    (hx : ∀ k u,x k u∈Icc (0:ℝ) 1) (hb : ∀ k,b k∈Icc (0:ℝ) 1)
    (n : ℕ) (u v : History n) :
    (Measure.pi (fun _ : Fin n => unitUniform)) {U | uniformGenerate x b n U=(u,v)} =
      ENNReal.ofReal (samplePair x b n u v) := by
  simp only [generate_event_is_rectangle,Measure.pi_pi]
  induction n with
  | zero => simp [samplePair]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [candidateCells,Fin.lastCases_last,Fin.lastCases_castSucc]
    rw [ih u.1 v.1, continuous_cell_exact (hx n u.1).1 (hx n u.1).2 (hb n).1 (hb n).2]
    rw [← ENNReal.ofReal_mul (pair_mass_nonneg x b hx hb n u.1 v.1)]
    rfl

end
end FranklV10MaskedUniformProcess
#print axioms FranklV10MaskedUniformProcess.uniform_process_actual_law
