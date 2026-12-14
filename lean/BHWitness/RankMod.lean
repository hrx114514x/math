import BHWitness.Local
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

namespace BHWitness
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

instance prime149 : Fact (Nat.Prime 149) := ⟨by decide⟩

def mat (R : Type) [Zero R] [One R] : Matrix I I R :=
  fun v e => if e ∈ inc v then 1 else 0

theorem mat_times (R : Type) [Ring R] (a : I → R) (v : I) :
  (mat R).mulVec a v = ∑ e ∈ inc v, a e := by
  simp [mat, Matrix.mulVec, dotProduct, ite_mul, ← Finset.sum_filter]

def base : Matrix T T Q :=
  fun i j => ∑ s ∈ (slots i).toFinset, if s.1 = j then 1 else 0

def invBase : Matrix T T Q := invEntry

theorem base_inverse_entry (i j : T) :
    (invBase * base) i j = (1 : Matrix T T Q) i j := by
  exact (show ∀ a b : T, (invBase * base) a b = (1 : Matrix T T Q) a b from by native_decide) i j

theorem base_inverse : invBase * base = 1 := by
  ext i j
  exact base_inverse_entry i j

theorem base_zero (b : T → Q) (h : base.mulVec b = 0) : b = 0 := by
  have e := congrArg (fun d => invBase.mulVec d) h
  change invBase.mulVec (base.mulVec b) = invBase.mulVec 0 at e
  rw [Matrix.mulVec_mulVec, base_inverse, Matrix.one_mulVec, Matrix.mulVec_zero] at e
  exact e

theorem base_times (b : T → Q) (i : T) :
    base.mulVec b i = ∑ s ∈ (slots i).toFinset, b s.1 := by
  classical
  simp only [Matrix.mulVec, dotProduct, base, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

abbrev Space := I → Q
abbrev End := Module.End Q Space

local instance : CharP End 149 := charP_of_injective_algebraMap' Q End 149

def sh : End where
  toFun a v := a (rightTranslate 1 v)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def d : End := sh - 1

theorem sh_pow (n : ℕ) (a : Space) (v : I) :
    (sh^n) a v = a (rightTranslate (n : Q) v) := by
  induction n generalizing v with
  | zero => simp [rightTranslate]
  | succ n ih =>
    rw [pow_succ']
    change (sh^n) a (rightTranslate 1 v) = _
    rw [ih]
    congr 1
    ext <;> simp [rightTranslate, Nat.cast_succ]
    abel

theorem d_nilpotent : d ^ 149 = 0 := by
  unfold d
  rw [sub_pow_char_of_commute 149 (Commute.one_right sh)]
  apply LinearMap.ext
  intro a
  funext v
  change (sh ^ 149) a v - a v = 0
  rw [sh_pow]
  change a (v.1, v.2 + (149 : Q)) - a v = 0
  have hz : (149 : Q) = 0 := by decide +kernel
  rw [hz, add_zero]
  exact sub_self _

theorem fixed_iterate (a : Space) (h : d a = 0) (i : T) (n : ℕ) :
    a (i, (n : Q)) = a (i, 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' := congrFun h (i, (n : Q))
    change a (i, (n : Q) + 1) - a (i, (n : Q)) = 0 at h'
    rw [Nat.cast_succ, sub_eq_zero.mp h', ih]

theorem fixed_constant (a : Space) (h : d a = 0) (v : I) :
    a v = a (v.1,0) := by
  obtain ⟨i,r⟩ := v
  simpa only [ZMod.natCast_zmod_val] using fixed_iterate a h i r.val

theorem commute_shift (a : Space) :
    (mat Q).mulVec (sh a) = sh ((mat Q).mulVec a) := by
  funext v
  change (mat Q).mulVec (sh a) v = (mat Q).mulVec a (rightTranslate 1 v)
  rw [mat_times, mat_times, translate_inc, Finset.sum_map]
  rfl

theorem preserve_kernel (a : Space) (h : (mat Q).mulVec a = 0) :
    (mat Q).mulVec (d a) = 0 := by
  change (mat Q).mulVec (sh a - a) = 0
  rw [Matrix.mulVec_sub, commute_shift, h, map_zero, sub_zero]

theorem fixed_and_kernel (a : Space) (h : (mat Q).mulVec a = 0) (hf : d a = 0) :
    a = 0 := by
  let b : T → Q := fun i => a (i,0)
  have hb : base.mulVec b = 0 := by
    funext i
    rw [base_times]
    have hi := congrFun h (i,0)
    rw [mat_times, inc, Finset.sum_map] at hi
    simpa only [fixed_constant a hf, Equiv.coe_toEmbedding, b, reflect] using hi
  have hz := base_zero b hb
  funext v
  rw [fixed_constant a hf]
  exact congrFun hz v.1

theorem kill_of_pow (n : ℕ) (a : Space) (h : (mat Q).mulVec a = 0)
    (hz : (d ^ n) a = 0) : a = 0 := by
  induction n generalizing a with
  | zero => simpa using hz
  | succ n ih =>
    apply fixed_and_kernel a h
    apply ih (d a) (preserve_kernel a h)
    rw [pow_succ] at hz
    exact hz

theorem finite_field_kernel (a : Space) (h : (mat Q).mulVec a = 0) : a = 0 := by
  apply kill_of_pow 149 a h
  rw [d_nilpotent]
  rfl

theorem finite_field_inj : Function.Injective (mat Q).mulVec := by
  intro a b h
  apply sub_eq_zero.mp
  apply finite_field_kernel
  rw [Matrix.mulVec_sub, h, sub_self]


#print axioms finite_field_inj
end BHWitness
