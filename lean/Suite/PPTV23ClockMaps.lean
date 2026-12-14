import Suite.PPTV23ClockArithmetic
import Suite.PPTV22SectionFiveMain

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "J" => PPTChoi.choi

def mapPower0 (G : M→ₗ[ℂ]M) : ℕ→M→ₗ[ℂ]M
  | 0 => LinearMap.id
  | n+1 => G.comp (mapPower0 G n)

theorem mapPower0_succ (G : M→ₗ[ℂ]M) (n : ℕ) :
    mapPower0 G (n+1)=iterPositive G n := by
  induction n with
  | zero => simp [mapPower0,iterPositive]
  | succ n ih => rw [mapPower0,ih,iterPositive]

theorem mapPower0_add (G : M→ₗ[ℂ]M) (n m : ℕ) :
    mapPower0 G (n+m)=(mapPower0 G m).comp (mapPower0 G n) := by
  induction m with
  | zero => simp [mapPower0]
  | succ m ih => rw [Nat.add_succ,mapPower0,ih,mapPower0,LinearMap.comp_assoc]

theorem mapPower0_unital_tp (G : M→ₗ[ℂ]M) (hu : G 1=1) (ht : ∀ X,(G X).trace=X.trace) (n : ℕ) :
    mapPower0 G n 1=1 ∧ ∀ X,(mapPower0 G n X).trace=X.trace := by
  induction n with
  | zero => simp [mapPower0]
  | succ n ih => simp [mapPower0,LinearMap.comp_apply,ih.1,ih.2,hu,ht]

def clockMaps (G : M→ₗ[ℂ]M) (K : ℕ) (h : 0<K) (n : ℕ) :
    DependentBlockMaps (fun _ : Fin K => A) :=
  fun i j => if clockEnd K h i n=j then mapPower0 G (clockWraps K i n) else 0

theorem clockMaps_mul (G : M→ₗ[ℂ]M) (K : ℕ) (h : 0<K) (n m : ℕ) :
    ∀ i j, (∑ l,(clockMaps G K h m l j).comp (clockMaps G K h n i l))=
      clockMaps G K h (n+m) i j := by
  intro i j
  rw [Finset.sum_eq_single (clockEnd K h i n)]
  · by_cases he : clockEnd K h (clockEnd K h i n) m=j
    · simp only [clockMaps,if_true,clockEnd_add,he]
      rw [clockWraps_add K h i n m,mapPower0_add]
    · simp [clockMaps,clockEnd_add,he]
  · intro l _ hl
    simp [clockMaps,Ne.symm hl]
  · simp

theorem actual_clock_clockShift_product (G : M→ₗ[ℂ]M) (K : ℕ) (h : 0<K) (n m : ℕ) :
    (assembledBlockLinearMap (fun _ : Fin K => A) (clockMaps G K h m)).comp
      (assembledBlockLinearMap (fun _ : Fin K => A) (clockMaps G K h n))=
      assembledBlockLinearMap (fun _ : Fin K => A) (clockMaps G K h (n+m)) := by
  rw [assembled_comp_dependentBlock]
  congr 1
  funext i j
  exact clockMaps_mul G K h n m i j

theorem actual_clock_iterate (G : M→ₗ[ℂ]M) (K : ℕ) (h : 0<K) (n : ℕ) :
    iterPositive (assembledBlockLinearMap (fun _ : Fin K => A) (clockMaps G K h 1)) n =
      assembledBlockLinearMap (fun _ : Fin K => A) (clockMaps G K h (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterPositive,ih,actual_clock_clockShift_product]

theorem actual_clock_corner_wraps (G : M→ₗ[ℂ]M) (K : ℕ) (h : 0<K) (n : ℕ) (i : Fin K) :
    (J (assembledBlockLinearMap (fun _ : Fin K => A) (clockMaps G K h n))).submatrix (pairBlockEmbed (fun _ : Fin K => A) i (clockEnd K h i n))
        (pairBlockEmbed (fun _ : Fin K => A) i (clockEnd K h i n)) =
      J (mapPower0 G (clockWraps K i n)) := by
  ext p q
  rw [Matrix.submatrix_apply,assembled_choi_inside]
  simp [clockMaps]

#print axioms actual_clock_iterate
#print axioms actual_clock_corner_wraps
end
end LeanSuite.PPTSlot
