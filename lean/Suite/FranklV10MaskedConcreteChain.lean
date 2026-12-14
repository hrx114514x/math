import Suite.FranklV10MaskedChain
import Suite.FranklV10MaskedProduct
import Mathlib.Data.Fintype.Prod

namespace FranklV10MaskedConcreteChain
open Finset FranklV10Coupling FranklV10MaskedConstants FranklV10MaskedChain FranklV10MaskedProduct
noncomputable section
variable {W : Type*}

/-- Concrete binary histories, recording exactly the first k bits. -/
def History : ℕ → Type
  | 0 => Unit
  | k+1 => History k × Bool

instance historyFintype : ∀ k, Fintype (History k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => @instFintypeProd (History k) Bool (historyFintype k) inferInstance

def trace (bits : W→ℕ→Bool) : (k : ℕ) → W → History k
  | 0, _ => ()
  | k+1, w => (trace bits k w,bits w k)

def prefixMass (S : Finset W) (p : W→ℝ) (bits : W→ℕ→Bool) (k : ℕ) (h : History k) : ℝ :=
  @eventMass W S p (fun w => trace bits k w=h) (fun _ => Classical.propDecidable _)

def appendedMass (S : Finset W) (p : W→ℝ) (bits : W→ℕ→Bool)
    (k : ℕ) (h : History k) (b : Bool) : ℝ :=
  @eventMass W S p (fun w => trace bits k w=h ∧ bits w k=b) (fun _ => Classical.propDecidable _)

theorem prefix_mass_split (S : Finset W) (p : W→ℝ) (bits : W→ℕ→Bool) (k : ℕ) (h : History k) :
    prefixMass S p bits k h = appendedMass S p bits k h true+appendedMass S p bits k h false := by
  classical
  unfold prefixMass appendedMass eventMass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro w hw
  by_cases he : trace bits k w=h <;> cases hb : bits w k <;> simp [he,hb]

theorem next_prefix_mass (S : Finset W) (p : W→ℝ) (bits : W→ℕ→Bool)
    (k : ℕ) (h : History k) (b : Bool) :
    prefixMass S p bits (k+1) (h,b) = appendedMass S p bits k h b := by
  classical
  unfold prefixMass appendedMass eventMass
  apply sum_congr rfl
  intro w hw
  have hc : trace bits (k+1) w=(h,b) ↔ trace bits k w=h ∧ bits w k=b := by
    change (trace bits k w,bits w k)=(h,b) ↔ _
    simp only [Prod.mk.injEq]
  by_cases ht : trace bits (k+1) w=(h,b)
  · rw [if_pos ht,if_pos (hc.mp ht)]
  · rw [if_neg ht,if_neg (fun h => ht (hc.mpr h))]

def prefixEntropy (S : Finset W) (p : W→ℝ) (bits : W→ℕ→Bool) (k : ℕ) : ℝ :=
  ∑ h : History k,entropyTerm (prefixMass S p bits k h)

theorem appended_mass_nonneg (S : Finset W) (p : W→ℝ) (bits : W→ℕ→Bool)
    (hn : ∀ w∈S,0≤p w) (k : ℕ) (h : History k) (b : Bool) :
    0≤appendedMass S p bits k h b := by
  unfold appendedMass eventMass
  exact sum_nonneg (fun w hw => by split <;> first | exact hn w hw | exact le_rfl)

/-- Exact Shannon chain increment for an actual finite law on words,
with the true binary event defined by coordinate k and all predecessors. -/
theorem prefix_entropy_increment (S : Finset W) (p : W→ℝ) (bits : W→ℕ→Bool)
    (hn : ∀ w∈S,0≤p w) (k : ℕ) :
    prefixEntropy S p bits (k+1)-prefixEntropy S p bits k =
      ∑ h : History k,prefixMass S p bits k h*
        bitEntropy (appendedMass S p bits k h true/prefixMass S p bits k h) := by
  classical
  let a := fun h => appendedMass S p bits k h true
  let b := fun h => appendedMass S p bits k h false
  have hnext : prefixEntropy S p bits (k+1) =
      ∑ h : History k,(entropyTerm (a h)+entropyTerm (b h)) := by
    unfold prefixEntropy
    change (∑ h : History k × Bool,entropyTerm (prefixMass S p bits (k+1) h))=_
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro h hh
    simp [Fintype.sum_bool,next_prefix_mass,a,b,add_comm]
  have he := entropy_binary_chain univ a b
    (fun h _ => appended_mass_nonneg S p bits hn k h true)
    (fun h _ => appended_mass_nonneg S p bits hn k h false)
  dsimp [a,b] at he hnext
  simp_rw [← prefix_mass_split S p bits k] at he
  rw [hnext,he]
  unfold prefixEntropy
  ring

end
end FranklV10MaskedConcreteChain
#print axioms FranklV10MaskedConcreteChain.prefix_entropy_increment
