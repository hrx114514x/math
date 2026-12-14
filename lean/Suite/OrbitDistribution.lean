import BHWitness.Local
import BHWitness.Linear
import Mathlib.Data.Fintype.BigOperators

namespace BHWitness.OrbitDistribution

open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 15000

abbrev Level := Fin 4
abbrev State := Option (Q × Level)

def offsets : List Nat :=
  [0,0,0,6,0,1,1,0,0,2,0,0,0,0,0,2,0,3,0,0,0,1,1,1,2,1,3,0,6,2]

def off (j : T) : Q := (offsets[j.val]?.getD 0 : ℕ)

def takeType (k : Level) (j : T) : Bool :=
  if k.val = 0 then true
  else if k.val = 1 then decide (j.val < 12 ∨ 19 ≤ j.val)
  else if k.val = 2 then decide (j.val < 12)
  else decide (j.val < 4)

def pay (k : Level) : ℚ :=
  match k.val with
  | 0 => 46/10845
  | 1 => 2/10845
  | 2 => 2/10845
  | _ => 295/197379

def atomPay : State → ℚ
  | none => 74/819
  | some (_,k) => pay k

def shiftedEdge (r : Q) : T ↪ I where
  toFun j := (j, off j + r)
  inj' := fun _ _ h => congrArg Prod.fst h

def atom : State → Finset I
  | none => ∅
  | some (r,k) => ((Finset.univ : Finset T).filter (fun j => takeType k j = true)).map (shiftedEdge r)

def IsMatching (M : Finset I) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (pts e) (pts f)

theorem shifted_mem (e : I) (r : Q) (k : Level) :
    e ∈ atom (some (r,k)) ↔ takeType k e.1 = true ∧ e.2 = off e.1 + r := by
  rcases e with ⟨j,s⟩
  change (j,s) ∈ ((Finset.univ : Finset T).filter
    (fun a => takeType k a = true)).map (shiftedEdge r) ↔
      takeType k j = true ∧ s = off j + r
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    have hj := congrArg Prod.fst he
    change a = j at hj
    subst a
    exact ⟨(Finset.mem_filter.mp ha).2, (congrArg Prod.snd he).symm⟩
  · rintro ⟨h,rfl⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem base_is_matching :
    ∀ j k : T, j ≠ k → Disjoint (pts (j, off j)) (pts (k, off k)) := by
  native_decide

theorem valid_atoms (a : State) : IsMatching (atom a) := by
  cases a with
  | none => simp [atom,IsMatching]
  | some z =>
    obtain ⟨r,k⟩ := z
    rintro ⟨i,s⟩ hs ⟨j,t⟩ ht hn
    have h₁ : s = off i + r := ((shifted_mem (i,s) r k).mp hs).2
    have h₂ : t = off j + r := ((shifted_mem (j,t) r k).mp ht).2
    subst s
    subst t
    have hij : i ≠ j := by intro h; subst j; exact hn rfl
    change Disjoint (pts (rightTranslate r (i,off i)))
      (pts (rightTranslate r (j,off j)))
    rw [pts_translate, pts_translate, Finset.disjoint_map]
    exact base_is_matching i j hij

theorem atom_weight_pos (a : State) : 0 < atomPay a := by
  cases a with
  | none => norm_num [atomPay]
  | some z =>
    obtain ⟨r,k⟩ := z
    fin_cases k <;> norm_num [atomPay,pay]

theorem pay_total : (∑ k : Level, pay k) = 5/819 := by decide +kernel

theorem total_weight : (∑ a : State, atomPay a) = 1 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  change 74/819 + (∑ _r : Q, ∑ k : Level, pay k) = 1
  rw [pay_total, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  norm_num

theorem level_marginal (j : T) :
    (∑ k : Level, if takeType k j = true then pay k else 0) = discounted (j,0) := by
  fin_cases j <;> decide +kernel

theorem sum_one_fibre (j : T) (s : Q) (k : Level) :
    (∑ r : Q, if (j,s) ∈ atom (some (r,k)) then pay k else 0) =
      if takeType k j = true then pay k else 0 := by
  simp only [shifted_mem]
  have he (r : Q) : s = off j + r ↔ r = s - off j := by
    constructor <;> intro h
    · rw [h]; abel
    · rw [h]; abel
  simp_rw [he]
  by_cases hk : takeType k j = true
  · simp [hk, Finset.sum_ite_eq']
  · simp [hk]

theorem exact_marginal (e : I) :
    (∑ a : State, if e ∈ atom a then atomPay a else 0) = disc (pts e).card * x e := by
  rcases e with ⟨j,s⟩
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  change (if (j,s) ∈ (∅ : Finset I) then atomPay none else 0) +
    (∑ r : Q, ∑ k : Level, if (j,s) ∈ atom (some (r,k)) then pay k else 0) = _
  simp only [Finset.not_mem_empty, if_false, zero_add]
  rw [Finset.sum_comm]
  change (∑ k : Level, ∑ r : Q, if (j,s) ∈ atom (some (r,k)) then pay k else 0) = _
  simp_rw [sum_one_fibre]
  rw [level_marginal, ← discount_is_actual_rank]
  rfl

theorem state_count : Fintype.card State = 597 := by
  simp [State,Q, Level,Fintype.card_prod,ZMod.card]

/-- Finite probability law on matchings, with the exact FKS marginals,
for the same instance where the Bansal–Harris local selection rule fails. -/
theorem FKS_marginals_on_4470_witness :
    (∀ a : State, IsMatching (atom a)) ∧
    (∀ a : State, 0 < atomPay a) ∧
    (∑ a : State, atomPay a) = 1 ∧
    (∀ e : I, (∑ a : State, if e ∈ atom a then atomPay a else 0) =
      disc (pts e).card * x e) :=
  ⟨valid_atoms, atom_weight_pos, total_weight, exact_marginal⟩

#print axioms FKS_marginals_on_4470_witness

end BHWitness.OrbitDistribution
