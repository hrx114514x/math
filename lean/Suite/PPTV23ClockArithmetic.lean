import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace LeanSuite.PPTSlot

def clockEnd (K : ℕ) (h : 0<K) (i : Fin K) (n : ℕ) : Fin K :=
  ⟨(i.val+n)%K,Nat.mod_lt _ h⟩

def clockWraps (K : ℕ) (i : Fin K) (n : ℕ) : ℕ := (i.val+n)/K

theorem clockEnd_add (K : ℕ) (h : 0<K) (i : Fin K) (n m : ℕ) :
    clockEnd K h i (n+m)=clockEnd K h (clockEnd K h i n) m := by
  apply Fin.ext
  simp only [clockEnd]
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem clockWraps_add (K : ℕ) (h : 0<K) (i : Fin K) (n m : ℕ) :
    clockWraps K i (n+m)=clockWraps K i n+clockWraps K (clockEnd K h i n) m := by
  simp only [clockWraps,clockEnd]
  have e := Nat.mod_add_div (i.val+n) K
  calc
    (i.val+(n+m))/K = (((i.val+n)%K+m) + K*((i.val+n)/K))/K := by congr 1; omega
    _ = ((i.val+n)%K+m)/K+(i.val+n)/K := by rw [Nat.add_mul_div_left _ _ h]
    _ = _ := Nat.add_comm _ _

theorem no_wrap_before_increment (K : ℕ) (h : 0<K) (i : Fin K) :
    clockWraps K i 1=if i.val+1=K then 1 else 0 := by
  unfold clockWraps
  by_cases he : i.val+1=K
  · simp [he,Nat.div_self h]
  · have lt : i.val+1<K := by have z := i.isLt; omega
    simp [he,Nat.div_eq_of_lt lt]

theorem every_clock_start_wraps (K : ℕ) (h : 0<K) (i : Fin K) (n : ℕ) (hn : K≤n) :
    1≤clockWraps K i n := by
  apply (Nat.le_div_iff_mul_le h).2
  simp
  omega

theorem start_zero_wraps (K : ℕ) (h : 0<K) (n : ℕ) :
    clockWraps K (⟨0,h⟩:Fin K) n=n/K := by simp [clockWraps]

#print axioms clockWraps_add
#print axioms every_clock_start_wraps
end LeanSuite.PPTSlot
