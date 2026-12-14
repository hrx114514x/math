import BHWitness.Tables
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BHWitness
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def numerator (j : T) : ℕ :=
  if j.val < 4 then 20 else if j.val < 12 then 25 else if j.val < 19 then 23 else 24

def x (e : I) : ℚ := (numerator e.1 : ℚ) / 360

def w (j : T) : ℕ := if j.val < 4 then 10 else 16

def disc (n : ℕ) : ℚ := (n : ℚ) / ((n : ℚ)^2 - n + 1)
def discounted (e : I) : ℚ := disc (w e.1) * x e

def col (j : T) : List I :=
  (List.finRange 30).flatMap (fun i =>
    ((slots i).filter fun a => a.1 = j).map (fun a => (i, a.2)))

def rightTranslate (t : Q) : I ≃ I where
  toFun a := (a.1, a.2 + t)
  invFun a := (a.1, a.2 - t)
  left_inv a := by cases a; simp
  right_inv a := by cases a; simp

def reflect (t : Q) : I ≃ I where
  toFun a := (a.1, t - a.2)
  invFun a := (a.1, t - a.2)
  left_inv a := by cases a; simp
  right_inv a := by cases a; simp

def pts (e : I) : Finset I := (col e.1).toFinset.map (rightTranslate e.2).toEmbedding
def inc (v : I) : Finset I := (slots v.1).toFinset.map (reflect v.2).toEmbedding
def closed (e : I) : Finset I := (pts e).biUnion inc

def mass (e : I) : ℚ := ∑ f ∈ closed e, discounted f

def Feasible (a : I → ℚ) : Prop :=
  (∀ e, 0 ≤ a e) ∧ ∀ v, (∑ e ∈ inc v, a e) ≤ 1

theorem col_mem (i j : T) (s : Q) : (i,s) ∈ col j ↔ (j,s) ∈ slots i := by
  unfold col
  constructor
  · intro h
    obtain ⟨i', _, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨j',s'⟩, ha, hp⟩ := List.mem_map.mp hi
    obtain ⟨he, hj⟩ := List.mem_filter.mp ha
    change (i',s') = (i,s) at hp
    have hp₁ := congrArg Prod.fst hp
    have hp₂ := congrArg Prod.snd hp
    change i' = i at hp₁
    change s' = s at hp₂
    have hj' : j' = j := of_decide_eq_true hj
    simpa only [hp₁,hp₂,hj'] using he
  · intro h
    apply List.mem_flatMap.mpr
    exact ⟨i, List.mem_finRange _, List.mem_map.mpr
      ⟨(j,s), List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩⟩

theorem mem_pts (v e : I) : v ∈ pts e ↔ (e.1, v.2 - e.2) ∈ slots v.1 := by
  rw [pts, Finset.mem_map_equiv]
  rw [List.mem_toFinset]
  exact col_mem v.1 e.1 (v.2 - e.2)

theorem mem_inc (v e : I) : e ∈ inc v ↔ (e.1, v.2 - e.2) ∈ slots v.1 := by
  rw [inc, Finset.mem_map_equiv, List.mem_toFinset]
  rfl

theorem incidence_dual (v e : I) : v ∈ pts e ↔ e ∈ inc v :=
  (mem_pts v e).trans (mem_inc v e).symm

theorem translate_inc (v : I) (t : Q) :
    inc (rightTranslate t v) = (inc v).map (rightTranslate t).toEmbedding := by
  ext e
  rw [Finset.mem_map_equiv, mem_inc, mem_inc]
  change (e.1, v.2 + t - e.2) ∈ slots v.1 ↔
    (e.1, v.2 - (e.2 - t)) ∈ slots v.1
  rw [show v.2 + t - e.2 = v.2 - (e.2 - t) by abel]

theorem pts_translate (e : I) (t : Q) :
    pts (rightTranslate t e) = (pts e).map (rightTranslate t).toEmbedding := by
  ext v
  rw [Finset.mem_map_equiv, mem_pts, mem_pts]
  change (e.1, v.2 - (e.2 + t)) ∈ slots v.1 ↔
    (e.1, v.2 - t - e.2) ∈ slots v.1
  rw [show v.2 - (e.2 + t) = v.2 - t - e.2 by abel]

theorem translate_closed (e : I) (t : Q) :
    closed (rightTranslate t e) = (closed e).map (rightTranslate t).toEmbedding := by
  ext f
  rw [Finset.mem_map_equiv]
  simp only [closed, pts_translate, Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨v,hv,rfl⟩, hf⟩
    change f ∈ inc (rightTranslate t v) at hf
    rw [translate_inc, Finset.mem_map_equiv] at hf
    exact ⟨v,hv,hf⟩
  · rintro ⟨v,hv,hf⟩
    refine ⟨rightTranslate t v, ⟨v,hv,rfl⟩, ?_⟩
    rwa [translate_inc, Finset.mem_map_equiv]

theorem mass_translate (e : I) (t : Q) : mass (rightTranslate t e) = mass e := by
  rw [mass, translate_closed, Finset.sum_map]
  rfl

theorem x_pos (e : I) : 0 < x e := by
  have h : 0 < numerator e.1 := by
    unfold numerator
    split_ifs <;> omega
  exact div_pos (by exact_mod_cast h) (by norm_num)

def rowLoad (i : T) : ℕ :=
  ((slots i).toFinset).sum (fun a => numerator a.1)

theorem row_load (i : T) : rowLoad i = 360 := by
  fin_cases i <;> native_decide

theorem all_tight (v : I) : (∑ e ∈ inc v, x e) = 1 := by
  unfold inc
  rw [Finset.sum_map]
  change (∑ a ∈ (slots v.1).toFinset, (numerator a.1 : ℚ) / 360) = 1
  rw [← Finset.sum_div]
  rw [← Nat.cast_sum]
  rw [show (∑ a ∈ (slots v.1).toFinset, numerator a.1) = 360 from row_load v.1]
  norm_num

theorem x_feasible : Feasible x :=
  ⟨fun e => (x_pos e).le, fun v => (all_tight v).le⟩

theorem column_sizes (j : T) : (col j).toFinset.card = w j := by
  fin_cases j <;> native_decide

theorem edge_card (e : I) : (pts e).card = w e.1 := by
  rw [pts, Finset.card_map, column_sizes]

theorem w_values (j : T) : w j = 10 ∨ w j = 16 := by
  unfold w
  split <;> simp

def lower : ℚ := 1 + 22/65793

theorem mass_lower_zero (j : T) : lower ≤ mass (j,0) := by
  fin_cases j <;> native_decide

theorem mass_lower (e : I) : lower ≤ mass e := by
  have h := mass_translate (e.1, 0) e.2
  have he : rightTranslate e.2 (e.1, 0) = e := by cases e; simp [rightTranslate]
  rw [he] at h
  rw [h]
  exact mass_lower_zero e.1

theorem min_at_type_four : mass (4,0) = lower := by native_decide

theorem stuck (e : I) : 1 < mass e := by
  exact lt_of_lt_of_le (by norm_num [lower]) (mass_lower e)

theorem discount_is_actual_rank (e : I) :
    discounted e = disc (pts e).card * x e := by rw [edge_card]; rfl

#print axioms stuck
#print axioms x_feasible
#print axioms min_at_type_four
end BHWitness
