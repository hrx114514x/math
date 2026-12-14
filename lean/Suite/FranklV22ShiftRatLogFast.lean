import Suite.FranklV22ShiftRatLog

namespace FranklV22ShiftRatLogFast
open Real Finset FranklV22ShiftRatLog FranklV10MaskedLogCertificate
set_option maxHeartbeats 690000

def grid : ℚ := 67108864

def trimLo (x : ℚ) : ℚ := (⌊x*grid⌋:ℤ)/grid
def trimHi (x : ℚ) : ℚ := (⌈x*grid⌉:ℤ)/grid

theorem grid_pos : 0<grid := by norm_num [grid]

theorem trim_bound (x : ℚ) : trimLo x≤x ∧ x≤trimHi x := by
  exact ⟨(div_le_iff₀ grid_pos).mpr (Int.floor_le _),
    (le_div_iff₀ grid_pos).mpr (Int.le_ceil _)⟩

theorem trimLo_1 {x : ℚ} (X : 1≤x) : 1≤trimLo x := by
  apply (le_div_iff₀ grid_pos).mpr
  rw [one_mul]
  change (67108864:ℚ)≤(⌊x*grid⌋:ℤ)
  have L : (67108864:ℤ)≤⌊x*grid⌋ := by
    rw [Int.le_floor]
    change grid≤x*grid
    simpa only [one_mul] using mul_le_mul_of_nonneg_right X grid_pos.le
  exact_mod_cast L

def lo8 (x : ℚ) : ℚ := ratPartial (base x) 8
def hi8 (x : ℚ) : ℚ := lo8 x+tail (base x) 8

theorem lo8_cast (x : ℚ) :
    (lo8 x:ℝ)=oddPartial (((x:ℝ)-1)/((x:ℝ)+1)) 8 := by
  unfold lo8 ratPartial base oddPartial oddTerm
  push_cast
  rfl

theorem hi8_cast (x : ℚ) :
    (hi8 x:ℝ)=oddPartial (((x:ℝ)-1)/((x:ℝ)+1)) 8+
      oddTailBound (((x:ℝ)-1)/((x:ℝ)+1)) 8 := by
  unfold hi8 tail base oddTailBound
  push_cast
  exact congrArg (· + _) (lo8_cast x)

theorem enclosure8 (x : ℚ) (X : 1≤x) :
    (lo8 x:ℝ)≤log (x:ℝ) ∧ log (x:ℝ)≤(hi8 x:ℝ) := by
  rw [lo8_cast,hi8_cast]
  exact log_enclosure_of_one_le (by exact_mod_cast X) 8

def lo2 : ℚ := lo8 2
def hi2 : ℚ := hi8 2

def fastLo (x : ℚ) : ℚ :=
  lo8 (trimLo (normalized x))+(shift x:ℚ)*(if 0≤shift x then lo2 else hi2)
def fastHi (x : ℚ) : ℚ :=
  hi8 (trimHi (normalized x))+(shift x:ℚ)*(if 0≤shift x then hi2 else lo2)

theorem directed_fast_log (x : ℚ) (X : 0<x) (Y : 1≤normalized x) :
    (fastLo x:ℝ)≤log (x:ℝ) ∧ log (x:ℝ)≤(fastHi x:ℝ) := by
  have ML := trimLo_1 Y
  have MH := Y.trans (trim_bound (normalized x)).2
  have N : (lo8 (trimLo (normalized x)):ℝ)≤log (normalized x:ℝ) ∧
      log (normalized x:ℝ)≤(hi8 (trimHi (normalized x)):ℝ) :=
    ⟨(enclosure8 _ ML).1.trans (log_le_log (by exact_mod_cast zero_lt_one.trans_le ML)
          (by exact_mod_cast (trim_bound (normalized x)).1)),
      (log_le_log (by exact_mod_cast zero_lt_one.trans_le Y)
          (by exact_mod_cast (trim_bound (normalized x)).2)).trans (enclosure8 _ MH).2⟩
  have T := enclosure8 2 (by norm_num)
  push_cast at T
  have hp : 0<(x:ℝ) := by exact_mod_cast X
  have he : log (x:ℝ)=log ((normalized x:ℚ):ℝ)+(shift x:ℝ)*log 2 := by
    unfold normalized
    push_cast
    rw [log_div hp.ne' (zpow_ne_zero _ (by norm_num)),log_zpow]
    ring
  unfold fastLo fastHi lo2 hi2
  split_ifs with hz
  · have h : 0≤(shift x:ℝ) := by exact_mod_cast hz
    push_cast
    rw [he]
    exact ⟨add_le_add N.1 (mul_le_mul_of_nonneg_left T.1 h),
      add_le_add N.2 (mul_le_mul_of_nonneg_left T.2 h)⟩
  · have h : (shift x:ℝ)≤0 := by exact_mod_cast (le_of_not_ge hz)
    push_cast
    rw [he]
    exact ⟨add_le_add N.1 (mul_le_mul_of_nonpos_left T.2 h),
      add_le_add N.2 (mul_le_mul_of_nonpos_left T.1 h)⟩

end FranklV22ShiftRatLogFast
#print axioms FranklV22ShiftRatLogFast.directed_fast_log
