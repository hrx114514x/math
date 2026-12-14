import Mathlib.Tactic

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2100000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable
noncomputable section

/-- Priority classes for one actual pair component. Boundary is an
explicit qualifier; the caller supplies the actual size and ν
identities of each exceptional class. -/
def samplingLedgerP (v ν : ℝ) (dirty boundary star path : Prop) : ℝ :=
  if 3 ≤ v∧¬dirty∧¬boundary∧¬star∧¬path then ν else 0
def samplingLedgerP₀ (v ν : ℝ) (dirty : Prop) : ℝ :=
  if 3 ≤ v∧dirty then ν else 0
def samplingLedgerB (dirty boundary star : Prop) : ℝ :=
  if ¬dirty∧¬boundary∧star then 1 else 0
def samplingLedgerA (dirty boundary path : Prop) : ℝ :=
  if ¬dirty∧¬boundary∧path then 1 else 0
def samplingLedgerJ (dirty J : Prop) : ℝ :=
  if ¬dirty∧J then 1 else 0
def samplingLedgerD₀ (dirty : Prop) : ℝ := if dirty then 1 else 0
def samplingLedgerD₁ (dirty boundary : Prop) : ℝ := if ¬dirty∧boundary then 1 else 0
def samplingLedgerL (v ν : ℝ) : ℝ := if 3 ≤ v then ν else 0

def samplingLedgerAccept4 (v : ℝ) (dirty star path J : Prop) : Prop :=
  dirty∨J∨(3 ≤ v∧¬star∧¬path)
def samplingLedgerAccept6 (v : ℝ) (dirty path : Prop) : Prop :=
  dirty∨(3 ≤ v∧¬path)

/-- Pointwise vertex budgets for the actual third-sample classes and
the exact nontrivial-ν decomposition. This algebra permits the
looser, orientation-safe averaging used in the Lean assembly. -/
theorem sampling_mark_ledger_local (v ν : ℝ) (dirty boundary star path J : Prop)
    (hSmall : v<3  →  v ≤ 2)
    (hRel : 3 ≤ v  →  v ≤ 3*ν)
    (hBoundary : boundary  →  3 ≤ v∧v ≤ 6∧ν ≤ 12)
    (hStar : star  →  v=4∧ν=2)
    (hPath : path  →  v=6∧ν=4)
    (hJ : J  →  v=2) :
    let P := samplingLedgerP v ν dirty boundary star path
    let P₀ := samplingLedgerP₀ v ν dirty
    let B := samplingLedgerB dirty boundary star
    let A := samplingLedgerA dirty boundary path
    let Jc := samplingLedgerJ dirty J
    let D₀ := samplingLedgerD₀ dirty
    let D₁ := samplingLedgerD₁ dirty boundary
    let L := samplingLedgerL v ν
    (if samplingLedgerAccept4 v dirty star path J then v else 0) ≤ 3*(P+P₀)+2*Jc+2*D₀+6*D₁ ∧
    (if samplingLedgerAccept6 v dirty path then v else 0) ≤ 3*(P+P₀)+4*B+2*D₀+6*D₁ ∧
    L ≤ P+P₀+2*B+4*A+12*D₁ := by
  classical
  dsimp only
  unfold samplingLedgerP samplingLedgerP₀ samplingLedgerB samplingLedgerA samplingLedgerJ
    samplingLedgerD₀ samplingLedgerD₁ samplingLedgerL samplingLedgerAccept4 samplingLedgerAccept6
  by_cases hd : dirty
  · by_cases hv : 3 ≤ v
    · simp only [hd,hv,true_or,not_true_eq_false,and_false,false_and,true_and,if_true,if_false]
      have HV := hRel hv
      constructor
      · linarith only [HV]
      · constructor <;> linarith only [HV]
    · have H := hSmall (lt_of_not_ge hv)
      simp only [hd,hv,true_or,not_true_eq_false,and_false,false_and,true_and,if_true,if_false]
      constructor
      · linarith only [H]
      · constructor <;> linarith only [H]
  · by_cases hb : boundary
    · obtain ⟨hv,hv₆,hN⟩ := hBoundary hb
      have hj : ¬J := fun H=>by have E:=hJ H; linarith only [E,hv]
      simp only [hd,hb,hv,hj,false_or,not_false_eq_true,not_true_eq_false,and_false,false_and,
        true_and,if_true,if_false,or_false,add_zero,mul_zero,zero_add]
      constructor
      · split <;> linarith only [hv₆]
      · constructor
        · split <;> linarith only [hv₆]
        · linarith only [hN]
    · by_cases hs : star
      · obtain ⟨rfl,rfl⟩ := hStar hs
        have hp : ¬path := fun H=>by have Eq:=(hPath H).1; norm_num at Eq
        have hJ' : ¬J := fun H=>by have Eq:=hJ H; norm_num at Eq
        norm_num [hd,hb,hs,hp,hJ']
      · by_cases hp : path
        · obtain ⟨rfl,rfl⟩ := hPath hp
          have hJ' : ¬J := fun H=>by have Eq:=hJ H; norm_num at Eq
          norm_num [hd,hb,hs,hp,hJ']
        · by_cases hv : 3 ≤ v
          · have hJ' : ¬J := fun H=>by have Eq:=hJ H; linarith only [hv,Eq]
            have H := hRel hv
            simp [hd,hb,hs,hp,hv,hJ',H]
          · have Hv := hSmall (lt_of_not_ge hv)
            by_cases hJ' : J
            · simp [hd,hb,hs,hp,hv,hJ',Hv]
            · simp [hd,hb,hs,hp,hv,hJ']

#print axioms sampling_mark_ledger_local
end
end FKS
