import Suite.PrattResumeTinySplit

namespace Pratt
noncomputable section
set_option maxHeartbeats 1000000

def prattGoodPath (G : ℕ→Prop) (q : ℕ) (w : List ℕ) : Prop :=
  (∀ m∈w,2≤m) ∧ ∀ i ≤ w.length,G (readPrimePath q (w.take i))

def prattLargeFirst (b : ℝ) (q : ℕ) : List ℕ→Prop
  | [] => False
  | m::_ => (Real.log (q:ℝ))^b<(m:ℝ)

def prattBlockWord (b : ℝ) (q : ℕ) : List ℕ→Prop
  | [] => False
  | m::w => (Real.log (q:ℝ))^b<(m:ℝ) ∧ prattTinyWord b (m*q+1) w

theorem pratt_good_concat_parts (G : ℕ→Prop) (q : ℕ) (u v : List ℕ)
    (H : prattGoodPath G q (u++v)) :
    prattGoodPath G q u ∧ prattGoodPath G (readPrimePath q u) v := by
  refine ⟨⟨fun m hm=>H.1 m (List.mem_append_left _ hm),fun i hi=>?_⟩,
    ⟨fun m hm=>H.1 m (List.mem_append_right _ hm),fun i hi=>?_⟩⟩
  · have HH := H.2 i (by rw [List.length_append]; omega)
    rwa [List.take_append_eq_append_take,Nat.sub_eq_zero_of_le hi,List.take_zero,List.append_nil] at HH
  · have HH := H.2 (u.length+i) (by rw [List.length_append]; omega)
    rw [List.take_append_eq_append_take,List.take_of_length_le (by omega),Nat.add_sub_cancel_left,readPrimePath_append] at HH
    exact HH

theorem pratt_good_path_end {G : ℕ→Prop} {q : ℕ} {w : List ℕ} (H : prattGoodPath G q w) :
    G (readPrimePath q w) := by simpa only [List.take_length] using H.2 w.length le_rfl

theorem pratt_good_path_increasing {G : ℕ→Prop} {q : ℕ} {w : List ℕ} (H : prattGoodPath G q w) :
    q≤readPrimePath q w :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0<2^w.length)).trans (primePath_doubling w q H.1)

/-- The first non-tiny step decomposes the word into a tiny initial run
    and a remainder either empty or genuinely starting with a large step. -/
theorem pratt_actual_initial_split (b : ℝ) (q : ℕ) (w : List ℕ)
    (H : ∀ m∈w,2≤m) :
    ∃ a z : List ℕ,a++z=w ∧ prattTinyWord b q a ∧
      (z=[] ∨ prattLargeFirst b (readPrimePath q a) z) := by
  induction w generalizing q with
  | nil => exact ⟨[],[],rfl,trivial,Or.inl rfl⟩
  | cons m w ih =>
    by_cases hM : (m:ℝ)≤(Real.log (q:ℝ))^b
    · obtain ⟨a,z,E,hA,hZ⟩:=ih (m*q+1) (fun m hm=>H m (List.mem_cons_of_mem _ hm))
      exact ⟨m::a,z,by rw [List.cons_append,E],⟨H m (List.mem_cons_self ..),hM,hA⟩,hZ⟩
    · exact ⟨[],m::w,rfl,trivial,Or.inr (lt_of_not_ge hM)⟩

theorem pratt_actual_first_block_split (b : ℝ) (q : ℕ) (w : List ℕ)
    (H : ∀ m∈w,2≤m) (hW : prattLargeFirst b q w) :
    ∃ a z : List ℕ,a++z=w ∧ prattBlockWord b q a ∧ z.length<w.length ∧
      (z=[] ∨ prattLargeFirst b (readPrimePath q a) z) := by
  cases w with
  | nil => exact False.elim hW
  | cons m w =>
    obtain ⟨a,z,E,hA,hZ⟩:=pratt_actual_initial_split b (m*q+1) w
      (fun m hm=>H m (List.mem_cons_of_mem _ hm))
    have Hlen := congrArg List.length E
    rw [List.length_append] at Hlen
    exact ⟨m::a,z,by rw [List.cons_append,E],⟨hW,hA⟩,by simp; omega,hZ⟩

#print axioms pratt_actual_first_block_split
end
end Pratt
