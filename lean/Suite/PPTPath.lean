import Mathlib.Tactic

namespace PPTPath

/-- Recorded count of steps on a directed clock that are not forward. -/
inductive Walk (m : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | nil (i : ℕ) : Walk m i i 0 0
  | forward {i j n b : ℕ} (hi : i < m) (h : Walk m (i+1) j n b) :
      Walk m i j (n+1) b
  | stay {i j n b : ℕ} (hi : i ≤ m) (h : Walk m i j n b) :
      Walk m i j (n+1) (b+1)
  | wrap {j n b : ℕ} (h : Walk m 0 j n b) :
      Walk m m j (n+1) (b+1)

theorem displacement {m i j n b : ℕ} (h : Walk m i j n b) :
    j + b ≤ i + n := by
  induction h <;> omega

/-- A length-m walk from 0 to m consists entirely of forward transitions. -/
theorem shortest_corner {m b : ℕ} (h : Walk m 0 m m b) : b = 0 := by
  have h' := displacement h
  omega

theorem pure_forward {m i j n : ℕ} (h : Walk m i j n 0) :
    j = i + n := by
  generalize hb : (0 : ℕ) = b at h
  induction h <;> omega

theorem finish_bound {m i j n b : ℕ} (hi : i ≤ m) (h : Walk m i j n b) : j ≤ m := by
  induction h <;> omega

/-- Any length-(m+1) walk in the clock has a stay or wrap transition. -/
theorem next_power_hits_breaking {m i j b : ℕ} (hi : i ≤ m)
    (h : Walk m i j (m+1) b) : 0 < b := by
  by_contra hn
  have hb : b = 0 := by omega
  subst b
  have hp := pure_forward h
  have hm := finish_bound hi h
  omega

theorem forward_exists {m i n : ℕ} (hi : i+n ≤ m) : Walk m i (i+n) n 0 := by
  induction n generalizing i with
  | zero => simpa using Walk.nil i
  | succ n ih =>
    have h := Walk.forward (show i < m by omega) (ih (i:=i+1) (by omega))
    have he : i+1+n = i+(n+1) := by omega
    rwa [he] at h

theorem forward_corner_exists (m : ℕ) : Walk m 0 m m 0 := by
  simpa using (forward_exists (m:=m) (i:=0) (n:=m) (by simp))

#print axioms shortest_corner
#print axioms next_power_hits_breaking
end PPTPath
