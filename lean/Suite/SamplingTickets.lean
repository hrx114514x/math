import Suite.SamplingRejection
import Mathlib.Data.Rat.Lemmas

/-! Executable conversion of a list of nonnegative rational law masses into
an integer ticket allocation and exact lookup of a slot in the final law.
Together with SamplingRejection this checks the fair-bit handoff in FKS
sampling §7, for every already-constructed finite rational distribution. -/

namespace LeanSuite.SamplingRejection

def commonDen (L : List ℚ) : ℕ := (L.map Rat.den).prod

def allocate : List ℚ → List ℕ
  | [] => []
  | w :: L => w.num.toNat * commonDen L :: (allocate L).map (fun n => n*w.den)

theorem commonDen_pos (L : List ℚ) : 0 < commonDen L := by
  induction L with
  | nil => simp [commonDen]
  | cons w L ih =>
    have hw := w.den_pos
    simpa only [commonDen, List.map_cons, List.prod_cons] using Nat.mul_pos hw ih

private theorem enlarge_slot {A d : ℕ} (hA : 0 < A) (hd : 0 < d) (w : ℚ) (q : ℕ)
    (h : w = (q:ℚ)/(A:ℚ)) : w = ((q*d:ℕ):ℚ)/((d*A:ℕ):ℚ) := by
  have hA' : (A:ℚ) ≠ 0 := by exact_mod_cast hA.ne'
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [h, Nat.cast_mul, Nat.cast_mul]
  field_simp <;> ring

private theorem enlarge_list {A d : ℕ} {L : List ℚ} {C : List ℕ}
    (hA : 0 < A) (hd : 0 < d)
    (h : List.Forall₂ (fun (w : ℚ) (q : ℕ) => w = (q:ℚ)/(A:ℚ)) L C) :
    List.Forall₂ (fun (w : ℚ) (q : ℕ) => w = (q:ℚ)/((d*A:ℕ):ℚ))
      L (C.map (fun q => q*d)) := by
  induction h with
  | nil => exact .nil
  | cons hhead _ ih => exact .cons (enlarge_slot hA hd _ _ hhead) ih

theorem allocate_eq_masses (L : List ℚ) (h : ∀ w ∈ L, 0 ≤ w) :
    List.Forall₂ (fun (w : ℚ) (q : ℕ) => w = (q:ℚ)/(commonDen L:ℚ)) L (allocate L) := by
  induction L with
    | nil => exact List.Forall₂.nil
    | cons w L ih =>
      have hw := h w (List.mem_cons_self ..)
      have hL : ∀ u ∈ L, 0 ≤ u := fun u hu => h u (List.mem_cons_of_mem _ hu)
      have hw_num : 0 ≤ w.num := Rat.num_nonneg.mpr hw
      have hz : ((w.num.toNat : ℕ) : ℤ) = w.num := Int.toNat_of_nonneg hw_num
      have hcast : (w.num.toNat : ℚ) = (w.num : ℚ) := by exact_mod_cast hz
      have hA := commonDen_pos L
      have hA' : (commonDen L:ℚ) ≠ 0 := by exact_mod_cast hA.ne'
      have hd' : (w.den:ℚ) ≠ 0 := by exact_mod_cast w.den_pos.ne'
      change List.Forall₂ (fun (u : ℚ) (t : ℕ) => u = (t:ℚ)/((w.den * commonDen L:ℕ):ℚ)) _
        (w.num.toNat * commonDen L :: (allocate L).map (fun n => n*w.den))
      constructor
      · rw [Nat.cast_mul, Nat.cast_mul,hcast]
        calc
          _ = (w.num:ℚ)/(w.den:ℚ) := (Rat.num_div_den w).symm
          _ = _ := by field_simp <;> ring
      · exact enlarge_list hA w.den_pos (ih hL)

theorem allocated_sum {L : List ℚ} {C : List ℕ} (A : ℕ)
    (h : List.Forall₂ (fun (w : ℚ) (q : ℕ) => w = (q:ℚ)/(A:ℚ)) L C) :
    L.sum = (C.sum:ℚ)/(A:ℚ) := by
  induction h with
  | nil => simp
  | cons hw _ ih =>
    simp only [List.sum_cons, Nat.cast_add]
    rw [hw, ih, add_div]

/-- For a probability law the slot counts cover the entire integer sample
space, with no normalization error and exactly the common denominator. -/
theorem allocate_normalized (L : List ℚ) (h : ∀ w ∈ L, 0 ≤ w) (hs : L.sum = 1) :
    0 < commonDen L ∧ (allocate L).sum = commonDen L ∧
    List.Forall₂ (fun (w : ℚ) (q : ℕ) => w = (q:ℚ)/(commonDen L:ℚ)) L (allocate L) := by
  have hPos := commonDen_pos L
  have hm := allocate_eq_masses L h
  have hRat := allocated_sum (commonDen L) hm
  rw [hs] at hRat
  have hd : (commonDen L:ℚ) ≠ 0 := by exact_mod_cast hPos.ne'
  have heq : ((allocate L).sum:ℚ) = (commonDen L:ℚ) := by
    field_simp [hd] at hRat
    rw [← Nat.cast_list_sum] at hRat
    exact hRat.symm
  exact ⟨hPos, by exact_mod_cast heq, hm⟩

/-- Lookup by successive subtraction. Returns none for unallocated codes. -/
def locate : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | q :: C, r =>
      if r < q then some 0 else (locate C (r-q)).map Nat.succ

theorem locate_exists_iff (C : List ℕ) (r : ℕ) :
    (∃ i, locate C r = some i) ↔ r < C.sum := by
  induction C generalizing r with
  | nil => simp [locate]
  | cons q C ih =>
    by_cases hr : r < q
    · simp [locate, hr]
      omega
    · rw [locate, if_neg hr]
      constructor
      · intro ⟨i,hi⟩
        cases hh : locate C (r-q) with
        | none => simp [hh] at hi
        | some j =>
          have hb := (ih _).mp ⟨j,hh⟩
          simp only [List.sum_cons]
          omega
      · intro hi
        have hlt : r-q < C.sum := by
          simp only [List.sum_cons] at hi
          omega
        obtain ⟨j,hj⟩ := (ih _).mpr hlt
        exact ⟨j+1, by simp [hj,Nat.succ_eq_add_one]⟩

theorem locate_exact_interval (pre post : List ℕ) (q r : ℕ) :
    locate (pre ++ q :: post) r = some pre.length ↔ pre.sum ≤ r ∧ r < pre.sum+q := by
  induction pre generalizing r with
  | nil =>
    simp only [List.nil_append, List.length_nil, List.sum_nil, zero_le, zero_add, true_and, locate]
    by_cases hr : r < q
    · simp [hr]
    · rw [if_neg hr, iff_false_intro hr]
      cases locate post (r-q) <;> simp
  | cons k pre ih =>
    simp only [List.cons_append, List.length_cons, List.sum_cons, locate]
    by_cases hr : r < k
    · simp [hr]
      omega
    · rw [if_neg hr]
      have haux : (locate (pre ++ q :: post) (r-k)).map Nat.succ =
          some (pre.length+1) ↔ locate (pre ++ q :: post) (r-k) = some pre.length := by
        cases locate (pre ++ q :: post) (r-k) <;> simp [Nat.succ_eq_add_one]
      rw [haux, ih]
      omega

#print axioms allocate_normalized
#print axioms locate_exists_iff
#print axioms locate_exact_interval
end LeanSuite.SamplingRejection
