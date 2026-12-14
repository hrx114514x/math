import Suite.FKSSamplingMarkAcceptance
import Suite.FKSSamplingActualTolerance

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

structure ActualSamplingMarkStats where
  regular : ℝ
  dirtyLarge : ℝ
  stars : ℝ
  paths : ℝ
  single : ℝ
  dirty : ℝ
  boundary : ℝ
  nu : ℝ

def samplingSmallBoundary (ed : E → Finset V) (h : E → ℝ) (τ σ ℓ : ℝ)
    (s t : Finset E) (off : highComponentVertex h τ s t → ℝ)
    (C : highComponentType ed h τ s t) : Prop :=
  3 ≤ (actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C).card ∧
  (actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C).card ≤ 6 ∧
  ℓ∈samplingActualBoundarySet ed h τ σ s t off C

def samplingActualPairMarkStats (ed : E → Finset V) (h : E → ℝ) (τ σ ℓ : ℝ)
    (Bad : Finset E → Prop) (s t : Finset E) (off : highComponentVertex h τ s t → ℝ) :
    ActualSamplingMarkStats :=
  let a := priceHigh h τ s
  let b := priceHigh h τ t
  let I := listedMatchingComponents ed a b
  let v (C : highComponentType ed h τ s t) : ℝ := (actualComponentVertices ed a b C).card
  let ν (C : highComponentType ed h τ s t) : ℝ := twowayHighNu ed h τ s t C
  let d (C : highComponentType ed h τ s t) := C∈actualDirtyComponents ed h τ σ Bad s t
  let bd := samplingSmallBoundary ed h τ σ ℓ s t off
  let b₄ := SamplingB4StructuralShape ed a b
  let b₆ := SamplingB6PossibleZeroShape ed h a b
  let J := SamplingJSingle ed a b
  ⟨∑ C∈I,samplingLedgerP (v C) (ν C) (d C) (bd C) (b₄ C) (b₆ C),
    ∑ C∈I,samplingLedgerP₀ (v C) (ν C) (d C),
    ∑ C∈I,samplingLedgerB (d C) (bd C) (b₄ C),
    ∑ C∈I,samplingLedgerA (d C) (bd C) (b₆ C),
    ∑ C∈I,samplingLedgerJ (d C) (J C),
    ∑ C∈I,samplingLedgerD₀ (d C),
    ∑ C∈I,samplingLedgerD₁ (d C) (bd C),
    ∑ C∈I,samplingLedgerL (v C) (ν C)⟩

theorem sampling_actual_ledger_component (ed : E → Finset V) (h : E → ℝ) (τ σ ℓ : ℝ)
    (Bad : Finset E → Prop) (s t : Finset E) (off : highComponentVertex h τ s t → ℝ)
    (C : highComponentType ed h τ s t) :
    let a := priceHigh h τ s
    let b := priceHigh h τ t
    let v : ℝ := (actualComponentVertices ed a b C).card
    let ν := twowayHighNu ed h τ s t C
    let d := C∈actualDirtyComponents ed h τ σ Bad s t
    let bd := samplingSmallBoundary ed h τ σ ℓ s t off C
    let b₄ := SamplingB4StructuralShape ed a b C
    let b₆ := SamplingB6PossibleZeroShape ed h a b C
    let J := SamplingJSingle ed a b C
    let P := samplingLedgerP v ν d bd b₄ b₆
    let P₀ := samplingLedgerP₀ v ν d
    let B := samplingLedgerB d bd b₄
    let A := samplingLedgerA d bd b₆
    let Jc := samplingLedgerJ d J
    let D₀ := samplingLedgerD₀ d
    let D₁ := samplingLedgerD₁ d bd
    let L := samplingLedgerL v ν
    (if samplingLedgerAccept4 v d b₄ b₆ J then v else 0) ≤ 3*(P+P₀)+2*Jc+2*D₀+6*D₁ ∧
    (if samplingLedgerAccept6 v d b₆ then v else 0) ≤ 3*(P+P₀)+4*B+2*D₀+6*D₁ ∧
    L ≤ P+P₀+2*B+4*A+12*D₁ := by
  intro a b v ν d bd b₄ b₆ J P P₀ B A Jc D₀ D₁ L
  apply sampling_mark_ledger_local v ν d bd b₄ b₆ J
  · intro hV
    change ((actualComponentVertices ed a b C).card:ℝ)<3 at hV
    have H : (actualComponentVertices ed a b C).card<3 := by exact_mod_cast hV
    change ((actualComponentVertices ed a b C).card:ℝ) ≤ 2
    exact_mod_cast (show (actualComponentVertices ed a b C).card ≤ 2 from by omega)
  · intro hV
    change (3:ℝ) ≤ ((actualComponentVertices ed a b C).card:ℝ) at hV
    have H : 3 ≤ (actualComponentVertices ed a b C).card := by exact_mod_cast hV
    exact (component_nontrivial_count_comparison ed a b C H).1
  · rintro ⟨hV,hV',_⟩
    change (3:ℝ) ≤ ((actualComponentVertices ed a b C).card:ℝ) ∧
      ((actualComponentVertices ed a b C).card:ℝ) ≤ 6 ∧ _
    exact ⟨by exact_mod_cast hV,by exact_mod_cast hV',sampling_boundary_component_nu_cap ed a b C hV hV'⟩
  · intro H
    obtain ⟨HV,HD⟩ := sampling_B4_actual_size_and_links ed a b C H
    change ((actualComponentVertices ed a b C).card:ℝ)=4 ∧
      2*((actualComponentLinks ed a b C).card:ℝ)-(actualComponentVertices ed a b C).card=2
    norm_num [HV,HD]
  · intro H
    obtain ⟨HV,HD⟩ := sampling_B6_actual_size_and_links ed h a b C H
    change ((actualComponentVertices ed a b C).card:ℝ)=6 ∧
      2*((actualComponentLinks ed a b C).card:ℝ)-(actualComponentVertices ed a b C).card=4
    norm_num [HV,HD]
  · intro H
    change ((actualComponentVertices ed a b C).card:ℝ)=2
    exact_mod_cast sampling_J_single_actual_size ed a b C H

/-- Actual mark capacities and the ν-decomposition for one pair. -/
theorem sampling_actual_ledger_pair (ed : E → Finset V) (h : E → ℝ) (τ σ ℓ : ℝ)
    (Bad : Finset E → Prop) (s t : Finset E) (off : highComponentVertex h τ s t → ℝ) :
    let S := samplingActualPairMarkStats ed h τ σ ℓ Bad s t off
    (∑ C∈samplingActualQualified4 ed h τ σ Bad s t,
      ((actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C).card:ℝ)) ≤ 
        3*(S.regular+S.dirtyLarge)+2*S.single+2*S.dirty+6*S.boundary ∧
    (∑ C∈samplingActualQualified6 ed h τ σ Bad s t,
      ((actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C).card:ℝ)) ≤ 
        3*(S.regular+S.dirtyLarge)+4*S.stars+2*S.dirty+6*S.boundary ∧
    S.nu ≤ S.regular+S.dirtyLarge+2*S.stars+4*S.paths+12*S.boundary := by
  classical
  intro S
  let I := listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t)
  have hC (C : highComponentType ed h τ s t) := sampling_actual_ledger_component ed h τ σ ℓ Bad s t off C
  have H4 := Finset.sum_le_sum (s:=I) (fun C _=>(hC C).1)
  have H6 := Finset.sum_le_sum (s:=I) (fun C _=>(hC C).2.1)
  have HL := Finset.sum_le_sum (s:=I) (fun C _=>(hC C).2.2)
  dsimp only [S,samplingActualPairMarkStats]
  unfold samplingActualQualified4 samplingActualQualified6
  simp only [Finset.sum_filter]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at H4 H6 HL
  exact ⟨H4,H6,HL⟩

#print axioms sampling_actual_ledger_component
#print axioms sampling_actual_ledger_pair
end
end FKS
