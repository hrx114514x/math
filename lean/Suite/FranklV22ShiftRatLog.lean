import Suite.FranklV10MaskedLogCertificate

namespace FranklV22ShiftRatLog
open Real Finset FranklV10MaskedLogCertificate

def ratPartial (x : ℚ) (n : ℕ) : ℚ :=
  ∑ k∈range n,2*(1/(2*(k:ℚ)+1))*x^(2*k+1)

def tail (x : ℚ) (n : ℕ) : ℚ :=
  2*(1/(2*(n:ℚ)+1))*x^(2*n+1)/(1-x^2)

def base (x : ℚ) : ℚ := (x-1)/(x+1)

def loBase (x : ℚ) : ℚ := ratPartial (base x) 17

def hiBase (x : ℚ) : ℚ := loBase x+tail (base x) 17

theorem cast_loBase (x : ℚ) :
    (loBase x : ℝ)=oddPartial (((x:ℝ)-1)/((x:ℝ)+1)) 17 := by
  unfold loBase ratPartial base oddPartial oddTerm
  push_cast
  rfl

theorem cast_hiBase (x : ℚ) :
    (hiBase x : ℝ)=oddPartial (((x:ℝ)-1)/((x:ℝ)+1)) 17+
      oddTailBound (((x:ℝ)-1)/((x:ℝ)+1)) 17 := by
  unfold hiBase tail base oddTailBound
  push_cast
  exact congrArg (· + _) (cast_loBase x)

theorem base_log (x : ℚ) (hx : 1≤x) :
    (loBase x : ℝ)≤log (x:ℝ) ∧ log (x:ℝ)≤(hiBase x : ℝ) := by
  rw [cast_loBase,cast_hiBase]
  have hx' : (1:ℝ)≤(x:ℝ) := by exact_mod_cast hx
  exact log_enclosure_of_one_le hx' 17

/-- An executable dyadic reduction; each returned shift is checked
in a finite certificate before the analytic enclosures are used. -/
def dyadic : ℕ→ℚ→ℤ
  | 0,_ => 0
  | n+1,x => if x<1 then dyadic n (2*x)-1 else if 2<x then dyadic n (x/2)+1 else 0

def shift (x : ℚ) := dyadic 32 x
def normalized (x : ℚ) := x/(2:ℚ)^shift x

def lower (x : ℚ) : ℚ :=
  loBase (normalized x)+(shift x : ℚ)*(if 0≤shift x then loBase 2 else hiBase 2)

def upper (x : ℚ) : ℚ :=
  hiBase (normalized x)+(shift x : ℚ)*(if 0≤shift x then hiBase 2 else loBase 2)

theorem directed_log (x : ℚ) (hx : 0<x) (hy : 1≤normalized x) :
    (lower x : ℝ)≤log (x:ℝ) ∧ log (x:ℝ)≤(upper x : ℝ) := by
  have hw := base_log (normalized x) hy
  have h2 := base_log 2 (by norm_num)
  push_cast at h2
  have hp : 0<(x:ℝ) := by exact_mod_cast hx
  have he : log (x:ℝ)=log ((normalized x:ℚ):ℝ)+(shift x:ℝ)*log 2 := by
    unfold normalized
    push_cast
    rw [log_div hp.ne' (zpow_ne_zero _ (by norm_num)),log_zpow]
    ring
  unfold lower upper
  split_ifs with hz
  · have hz' : 0≤(shift x:ℝ) := by exact_mod_cast hz
    push_cast
    rw [he]
    exact ⟨add_le_add hw.1 (mul_le_mul_of_nonneg_left h2.1 hz'),
      add_le_add hw.2 (mul_le_mul_of_nonneg_left h2.2 hz')⟩
  · have hz' : (shift x:ℝ)≤0 := by exact_mod_cast (le_of_not_ge hz)
    push_cast
    rw [he]
    exact ⟨add_le_add hw.1 (mul_le_mul_of_nonpos_left h2.2 hz'),
      add_le_add hw.2 (mul_le_mul_of_nonpos_left h2.1 hz')⟩

end FranklV22ShiftRatLog
#print axioms FranklV22ShiftRatLog.directed_log
