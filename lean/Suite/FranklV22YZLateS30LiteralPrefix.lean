import Mathlib.Data.Fintype.Pi
import Suite.FranklV22YZLateS30RawPayments
import Suite.FranklV22YZLateS30RawDeterministicReceipt

namespace FranklV22YZLateS30LiteralPrefix
open Real Set Finset
open scoped BigOperators
open FranklV22YZLateS30RawPayments (bernSupport)

section Forecast
variable {Ω P : Type*} [Fintype Ω]

noncomputable def prefixMass (law : Ω→ℝ) (pre : Ω→P) (k : P) : ℝ := by
  classical
  exact ∑ x,if pre x=k then law x else 0

noncomputable def bitMass (law : Ω→ℝ) (pre : Ω→P) (isOmitted : Ω→Bool) (k : P) (b : Bool) : ℝ := by
  classical
  exact ∑ x,if pre x=k ∧ isOmitted x=b then law x else 0

noncomputable def forecast (law : Ω→ℝ) (pre : Ω→P) (isOmitted : Ω→Bool) (k : P) : ℝ :=
  bitMass law pre isOmitted k true/prefixMass law pre k

theorem bitMass_nonneg (law : Ω→ℝ) (pre : Ω→P) (isOmitted : Ω→Bool) (k : P) (b : Bool)
    (P0 : ∀ x,0≤law x) : 0≤bitMass law pre isOmitted k b := by
  classical
  unfold bitMass
  exact Finset.sum_nonneg fun x _=>by split <;> simp [P0 x]

theorem prefixMass_split (law : Ω→ℝ) (pre : Ω→P) (isOmitted : Ω→Bool) (k : P) :
    prefixMass law pre k=bitMass law pre isOmitted k true+bitMass law pre isOmitted k false := by
  classical
  unfold prefixMass bitMass
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases Q : pre x=k <;> cases B : isOmitted x <;> simp [Q,B]

theorem prefixMass_positive_of_word (law : Ω→ℝ) (pre : Ω→P)
    (P0 : ∀ x,0<law x) (x : Ω) : 0<prefixMass law pre (pre x) := by
  classical
  unfold prefixMass
  have H : (if pre x=pre x then law x else 0)≤
      ∑ y,if pre y=pre x then law y else 0 :=
    Finset.single_le_sum (f:=fun y=>if pre y=pre x then law y else 0) (fun y _=>by dsimp only; split <;> simp [(P0 y).le]) (Finset.mem_univ x)
  exact (P0 x).trans_le (by simpa only [if_pos rfl] using H)

theorem has_bit_witness {law : Ω→ℝ} {pre : Ω→P} {isOmitted : Ω→Bool} {k : P} {b : Bool}
    (H : 0<bitMass law pre isOmitted k b) : ∃ x,pre x=k ∧ isOmitted x=b := by
  classical
  by_contra! N
  have E : bitMass law pre isOmitted k b=0 := by
    unfold bitMass
    exact Finset.sum_eq_zero (fun x _=>if_neg (fun h=>N x h.1 h.2))
  linarith only [H,E]

theorem bitMass_positive_of_word {law : Ω→ℝ} {pre : Ω→P} {isOmitted : Ω→Bool} {k : P} {b : Bool}
    (P0 : ∀ x,0<law x) {x : Ω} (H : pre x=k ∧ isOmitted x=b) :
    0<bitMass law pre isOmitted k b := by
  classical
  unfold bitMass
  have Q : (if pre x=k ∧ isOmitted x=b then law x else 0)≤
      ∑ y,if pre y=k ∧ isOmitted y=b then law y else 0 :=
    Finset.single_le_sum (f:=fun y=>if pre y=k ∧ isOmitted y=b then law y else 0) (fun y _=>by dsimp only; split <;> simp [(P0 y).le]) (Finset.mem_univ x)
  exact (P0 x).trans_le (by simpa only [if_pos H] using Q)

theorem forecast_domain (law : Ω→ℝ) (pre : Ω→P) (isOmitted : Ω→Bool) (k : P)
    (P0 : ∀ x,0≤law x) : forecast law pre isOmitted k∈Set.Icc (0:ℝ) 1 := by
  have E := prefixMass_split law pre isOmitted k
  have A := bitMass_nonneg law pre isOmitted k true P0
  have B := bitMass_nonneg law pre isOmitted k false P0
  have M0 : 0≤prefixMass law pre k := by linarith only [E,A,B]
  refine ⟨div_nonneg A M0,?_⟩
  rcases eq_or_lt_of_le M0 with V|V
  · simp [forecast,←V]
  · apply (div_le_one V).2
    linarith only [E,B]

theorem omit_witness_iff {law : Ω→ℝ} {pre : Ω→P} {isOmitted : Ω→Bool} {k : P}
    (P0 : ∀ x,0<law x) (M : 0<prefixMass law pre k) :
    (0<forecast law pre isOmitted k) ↔ ∃ x,pre x=k ∧ isOmitted x=true := by
  constructor
  · intro H
    have L : 0<bitMass law pre isOmitted k true := by simpa only [zero_mul] using (lt_div_iff₀ M).mp H
    exact has_bit_witness L
  · rintro ⟨x,H⟩
    exact div_pos (bitMass_positive_of_word P0 H) M

theorem present_witness_iff {law : Ω→ℝ} {pre : Ω→P} {isOmitted : Ω→Bool} {k : P}
    (P0 : ∀ x,0<law x) (M : 0<prefixMass law pre k) :
    forecast law pre isOmitted k<1 ↔ ∃ x,pre x=k ∧ isOmitted x=false := by
  have E := prefixMass_split law pre isOmitted k
  constructor
  · intro H
    have L : bitMass law pre isOmitted k true<prefixMass law pre k := (div_lt_one M).mp H
    exact has_bit_witness (by linarith only [E,L])
  · rintro ⟨x,H⟩
    have L := bitMass_positive_of_word P0 H
    exact (div_lt_one M).2 (by linarith only [E,L])

/-- Closure supplies an actual support witness in the original family
for either possible next bit of the join of two supported prefixes. -/
theorem actual_join_native_support (law : Ω→ℝ) (pre : Ω→P) (isOmitted : Ω→Bool)
    (join : Ω→Ω→Ω) (unionPre : P→P→P)
    (P0 : ∀ x,0<law x)
    (Pjoin : ∀ x y,pre (join x y)=unionPre (pre x) (pre y))
    (Ojoin : ∀ x y,isOmitted (join x y)=(isOmitted x && isOmitted y))
    (x y : Ω) :
    bernSupport (forecast law pre isOmitted (pre x)*forecast law pre isOmitted (pre y))
      (forecast law pre isOmitted (unionPre (pre x) (pre y))) := by
  have Mx := prefixMass_positive_of_word law pre P0 x
  have My := prefixMass_positive_of_word law pre P0 y
  have Mt : 0<prefixMass law pre (unionPre (pre x) (pre y)) := by
    rw [←Pjoin x y]
    exact prefixMass_positive_of_word law pre P0 (join x y)
  have XO := forecast_domain law pre isOmitted (pre x) (fun w=>(P0 w).le)
  have YO := forecast_domain law pre isOmitted (pre y) (fun w=>(P0 w).le)
  constructor
  · intro H
    have U : 0<forecast law pre isOmitted (pre x) := by
      by_contra! A
      linarith only [H,mul_nonpos_of_nonpos_of_nonneg A YO.1]
    have V : 0<forecast law pre isOmitted (pre y) := by
      by_contra! A
      linarith only [H,mul_nonpos_of_nonneg_of_nonpos XO.1 A]
    obtain ⟨x',px,ox⟩ := (omit_witness_iff P0 Mx).mp U
    obtain ⟨y',py,oy⟩ := (omit_witness_iff P0 My).mp V
    exact (omit_witness_iff P0 Mt).2
      ⟨join x' y',by rw [Pjoin,px,py],by simp [Ojoin,ox,oy]⟩
  · intro H
    by_cases X : forecast law pre isOmitted (pre x)<1
    · obtain ⟨x',px,ox⟩ := (present_witness_iff P0 Mx).mp X
      exact (present_witness_iff P0 Mt).2
        ⟨join x' y,by rw [Pjoin,px],by simp [Ojoin,ox]⟩
    · have ex : forecast law pre isOmitted (pre x)=1 := le_antisymm XO.2 (le_of_not_gt X)
      rw [ex,one_mul] at H
      obtain ⟨y',py,oy⟩ := (present_witness_iff P0 My).mp H
      exact (present_witness_iff P0 Mt).2
        ⟨join x y',by rw [Pjoin,py],by simp [Ojoin,oy]⟩

end Forecast
end FranklV22YZLateS30LiteralPrefix
#print axioms FranklV22YZLateS30LiteralPrefix.actual_join_native_support

namespace FranklV22YZLateS30LiteralPrefix
open Real Set Finset
open scoped BigOperators
open FranklV22YZLateS30RawAccount
open FranklV22YZLateS30RawPayments
  (bernSupport bernReceipt actual_independent_prefix_receipt_nonnegative)

theorem support_of_average {A : Type*} [Fintype A] (ρ p : A→ℝ) (q : ℝ)
    (R0 : ∀ a,0≤ρ a) (R1 : ∑ a,ρ a=1)
    (Sup : ∀ a,0<ρ a→bernSupport (p a) q) :
    bernSupport (∑ a,ρ a*p a) q := by
  constructor
  · intro H
    by_contra! Q
    have B : (∑ a,ρ a*p a)≤0 := Finset.sum_nonpos fun a _=>by
      rcases eq_or_lt_of_le (R0 a) with Z|P
      · simp [←Z]
      · have L : p a≤0 := le_of_not_gt (fun hp=>not_lt_of_ge Q ((Sup a P).1 hp))
        exact mul_nonpos_of_nonneg_of_nonpos P.le L
    exact not_le_of_gt H B
  · intro H
    by_contra! Q
    have B : 1≤∑ a,ρ a*p a := by
      rw [←R1]
      apply Finset.sum_le_sum
      intro a _
      rcases eq_or_lt_of_le (R0 a) with Z|P
      · simp [←Z]
      · have L : 1≤p a := le_of_not_gt (fun hp=>not_lt_of_ge Q ((Sup a P).2 hp))
        simpa only [mul_one] using mul_le_mul_of_nonneg_left L P.le
    exact not_le_of_gt H B

section Actual
variable {Ω C P J : Type*} [Fintype Ω] [Fintype C] [Fintype J]

/-- The actual nonnegative independent receiving term. The native
reference is the probability of the next original bit on the literal
union prefix determined by the receipt. The source word law is strictly
positive on its actual finite support. -/
theorem original_independent_receiving_from_closed_words_nonnegative
    (law : Ω→ℝ) (pre : Ω→P) (isOmitted : Ω→Bool)
    (join : Ω→Ω→Ω) (unionPre : P→P→P) (receipt : Ω→Ω→J) (trace : J→P)
    (P0 : ∀ x,0<law x)
    (Pjoin : ∀ x y,pre (join x y)=unionPre (pre x) (pre y))
    (Ojoin : ∀ x y,isOmitted (join x y)=(isOmitted x && isOmitted y))
    (Trace : ∀ x y,trace (receipt x y)=unionPre (pre x) (pre y))
    (v : C→ℝ) (w : C→Ω→ℝ) (z₀ : C×Ω)
    (V0 : ∀ c,0≤v c) (W0 : ∀ c x,0≤w c x) :
    let R := receiverOfReceipt v w (fun x y=>receipt x.2 y.2) z₀ V0 W0
    let rates : C→Ω→ℝ := fun _ x=>forecast law pre isOmitted (pre x)
    0≤bernReceipt R.weights (recOm R rates) (fun j=>forecast law pre isOmitted (trace j)) := by
  dsimp only
  let b : (C×Ω)→(C×Ω)→J := fun x y=>receipt x.2 y.2
  let R := receiverOfReceipt v w b z₀ V0 W0
  let rates : C→Ω→ℝ := fun _ x=>forecast law pre isOmitted (pre x)
  change 0≤bernReceipt R.weights (recOm R rates) (fun j=>forecast law pre isOmitted (trace j))
  have Dom (k : P) := forecast_domain law pre isOmitted k (fun x=>(P0 x).le)
  apply actual_independent_prefix_receipt_nonnegative R rates (fun j=>forecast law pre isOmitted (trace j))
    (fun _ x=>Dom (pre x))
  intro j J
  refine ⟨Dom (trace j),?_⟩
  let ρ : (C×Ω)×(C×Ω)→ℝ := fun u=>R.cell j u.2 u.1
  let p : (C×Ω)×(C×Ω)→ℝ := fun u=>pairOm rates u.2 u.1
  have Norm : ∑ u,ρ u=1 := by rw [Fintype.sum_prod_type]; exact R.cell_normalized j
  have H : bernSupport (∑ u,ρ u*p u) (forecast law pre isOmitted (trace j)) := by
    apply support_of_average ρ p _ (fun u=>R.cell_nonneg j u.2 u.1) Norm
    intro a Ha
    have G : 0<receiptCondition v w b z₀ j a.2 a.1 := Ha
    have Jp : 0<receiptMass v w b j := J
    unfold receiptCondition at G
    rw [if_neg Jp.ne'] at G
    have Raw : 0<receiptJoint v w b j a.2 a.1 := by
      simpa only [zero_mul] using (lt_div_iff₀ Jp).mp G
    classical
    unfold receiptJoint at Raw
    split at Raw
    · next E =>
      have L : trace j=unionPre (pre a.2.2) (pre a.1.2) := by
        rw [←show receipt a.2.2 a.1.2=j from E,Trace]
      rw [L]
      exact actual_join_native_support law pre isOmitted join unionPre P0 Pjoin Ojoin a.2.2 a.1.2
    · simp at Raw
  rw [Fintype.sum_prod_type] at H
  exact H

end Actual

def countBit (x y : Bool) : Fin 3 :=
  if x && y then 2 else if x || y then 1 else 0

def countPrefix {S : Type*} (x y : S→Bool) : S→Fin 3 :=
  fun j=>countBit (x j) (y j)

def unionOfCount {S : Type*} (receipt : S→Fin 3) : S→Bool :=
  fun j=>decide (receipt j≠0)

theorem literal_union_of_count {S : Type*} (x y : S→Bool) :
    unionOfCount (countPrefix x y)=(fun j=>x j || y j) := by
  funext j
  cases A : x j <;> cases B : y j <;> simp [countBit,countPrefix,unionOfCount,A,B]

end FranklV22YZLateS30LiteralPrefix
#print axioms FranklV22YZLateS30LiteralPrefix.original_independent_receiving_from_closed_words_nonnegative
#print axioms FranklV22YZLateS30LiteralPrefix.literal_union_of_count

namespace FranklV22YZLateS30LiteralPrefix
open Real Set Finset
open scoped BigOperators
open FranklV22YZLateS30RawAccount (receiverOfReceipt recOm)
open FranklV22YZLateS30RawPayments (bernReceipt)

section Family
variable {G P C : Type*} [DecidableEq G] [DecidableEq P] [Fintype P] [Fintype C]

abbrev OriginalWord (F : Finset (Finset G)) := ↥F

noncomputable def originalUniform {F : Finset (Finset G)} : OriginalWord F→ℝ :=
  fun _=>(F.card:ℝ)⁻¹

def originalPrefix {F : Finset (Finset G)} (places : P→G) (x : OriginalWord F) : P→Bool :=
  fun j=>decide (places j∈x.val)

def originalOmitBit {F : Finset (Finset G)} (i : G) (x : OriginalWord F) : Bool :=
  decide (i∉x.val)

def originalCountReceipt {F : Finset (Finset G)} (places : P→G) (x y : OriginalWord F) : P→Fin 3 :=
  countPrefix (originalPrefix places x) (originalPrefix places y)

noncomputable def originalNativeOmission {F : Finset (Finset G)} (places : P→G)
    (i : G) (trace : P→Bool) : ℝ :=
  forecast (originalUniform (F:=F)) (originalPrefix places) (originalOmitBit i) trace

/-- Actual original-family uniform word pair, literal count prefix, and
native uniform-family omission coordinate on its union prefix. Closure
is used to prove the forecast's supported endpoints rather than assuming
interiority or an abstract receiving sign. -/
theorem original_uniform_family_receiving_nonnegative (F : Finset (Finset G))
    (FN : F.Nonempty) (UC : ∀ a∈F,∀ b∈F,a∪b∈F) (places : P→G) (i : G)
    (v : C→ℝ) (w : C→OriginalWord F→ℝ) (defaultWord : C×OriginalWord F)
    (V0 : ∀ c,0≤v c) (W0 : ∀ c x,0≤w c x) :
    let R := receiverOfReceipt v w (fun x y=>originalCountReceipt places x.2 y.2) defaultWord V0 W0
    let rates := fun (_ : C) (x : OriginalWord F)=>originalNativeOmission (F:=F) places i (originalPrefix places x)
    0≤bernReceipt R.weights (recOm R rates)
      (fun j=>originalNativeOmission (F:=F) places i (unionOfCount j)) := by
  classical
  let join : OriginalWord F→OriginalWord F→OriginalWord F :=
    fun x y=>⟨x.val∪y.val,UC x.val x.property y.val y.property⟩
  let mulPre : (P→Bool)→(P→Bool)→(P→Bool) := fun a b j=>a j || b j
  have P0 : ∀ x : OriginalWord F,0<originalUniform x := by
    intro x
    unfold originalUniform
    exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr FN))
  have Pjoin (x y : OriginalWord F) :
      originalPrefix places (join x y)=mulPre (originalPrefix places x) (originalPrefix places y) := by
    funext j
    by_cases L : places j∈x.val <;> by_cases R : places j∈y.val <;>
      simp [originalPrefix,join,mulPre,Finset.mem_union,L,R]
  have Ojoin (x y : OriginalWord F) :
      originalOmitBit i (join x y)=(originalOmitBit i x && originalOmitBit i y) := by
    by_cases L : i∈x.val <;> by_cases R : i∈y.val <;>
      simp [originalOmitBit,join,Finset.mem_union,L,R]
  have E (x y : OriginalWord F) :
      unionOfCount (originalCountReceipt places x y)=mulPre (originalPrefix places x) (originalPrefix places y) :=
    literal_union_of_count _ _
  exact original_independent_receiving_from_closed_words_nonnegative
    originalUniform (originalPrefix places) (originalOmitBit i)
    join mulPre (originalCountReceipt places) unionOfCount P0 Pjoin Ojoin E
    v w defaultWord V0 W0

end Family
end FranklV22YZLateS30LiteralPrefix
#print axioms FranklV22YZLateS30LiteralPrefix.original_uniform_family_receiving_nonnegative

namespace FranklV22YZLateS30LiteralPrefix
open Real Set Finset
open scoped BigOperators
open FranklV22YZLateS30RawAccount (flatMass oneMean)

section Common
variable {Ω C : Type*} [Fintype Ω] [Fintype C]

noncomputable def commonJoint (law : Ω→ℝ) (common : Ω→C) (c : C) (x : Ω) : ℝ := by
  classical
  exact if common x=c then law x else 0

noncomputable def commonMass (law : Ω→ℝ) (common : Ω→C) (c : C) : ℝ :=
  ∑ x,commonJoint law common c x

noncomputable def commonLaw (law : Ω→ℝ) (common : Ω→C) (defaultWord : Ω) (c : C) (x : Ω) : ℝ := by
  classical
  exact if commonMass law common c=0 then (if x=defaultWord then 1 else 0)
      else commonJoint law common c x/commonMass law common c

theorem common_law_exact_factor (law : Ω→ℝ) (common : Ω→C) (x0 : Ω)
    (N0 : ∀ x,0≤law x) (N1 : ∑ x,law x=1) :
    (∀ c,0≤commonMass law common c)∧ (∑ c,commonMass law common c)=1 ∧
    (∀ c x,0≤commonLaw law common x0 c x) ∧ (∀ c,∑ x,commonLaw law common x0 c x=1) ∧
    (∀ c x,commonMass law common c*commonLaw law common x0 c x=commonJoint law common c x) ∧
    (∀ x,∑ c,flatMass (commonMass law common) (commonLaw law common x0) (c,x)=law x) := by
  classical
  have J0 (c : C) (x : Ω) : 0≤commonJoint law common c x := by
    unfold commonJoint
    split <;> simp [N0 x]
  have C0 (c : C) : 0≤commonMass law common c := Finset.sum_nonneg fun x _=>J0 c x
  have Tot : (∑ c,commonMass law common c)=1 := by
    unfold commonMass
    rw [Finset.sum_comm]
    simpa [commonJoint] using N1
  have W0 (c : C) (x : Ω) : 0≤commonLaw law common x0 c x := by
    unfold commonLaw
    split
    · split <;> norm_num
    · exact div_nonneg (J0 c x) (C0 c)
  have W1 (c : C) : (∑ x,commonLaw law common x0 c x)=1 := by
    by_cases Z : commonMass law common c=0
    · simp [commonLaw,Z]
    · simp only [commonLaw,Z,if_false,←Finset.sum_div]
      exact div_self Z
  have F (c : C) (x : Ω) :
      commonMass law common c*commonLaw law common x0 c x=commonJoint law common c x := by
    by_cases Z : commonMass law common c=0
    · have T : commonJoint law common c x≤commonMass law common c :=
        Finset.single_le_sum (fun y _=>J0 c y) (Finset.mem_univ x)
      have E := le_antisymm (T.trans_eq Z) (J0 c x)
      rw [Z,zero_mul,E]
    · unfold commonLaw
      rw [if_neg Z]
      field_simp [Z] <;> ring
  refine ⟨C0,Tot,W0,W1,F,?_⟩
  intro x
  simp only [flatMass,F,commonJoint]
  simp

end Common
end FranklV22YZLateS30LiteralPrefix
#print axioms FranklV22YZLateS30LiteralPrefix.common_law_exact_factor

namespace FranklV22YZLateS30LiteralPrefix
open Real Set Finset
open scoped BigOperators
open FranklV22YZLateS30RawAccount (oneMean)

section Tower
variable {Ω P C : Type*} [Fintype Ω] [Fintype P] [Fintype C]

theorem prefix_mass_times_forecast (law : Ω→ℝ) (pre : Ω→P) (isOmitted : Ω→Bool)
    (k : P) (N0 : ∀ x,0≤law x) :
    prefixMass law pre k*forecast law pre isOmitted k=bitMass law pre isOmitted k true := by
  have E := prefixMass_split law pre isOmitted k
  have A := bitMass_nonneg law pre isOmitted k true N0
  have B := bitMass_nonneg law pre isOmitted k false N0
  by_cases Z : prefixMass law pre k=0
  · have V : bitMass law pre isOmitted k true=0 := by linarith only [E,A,B,Z]
    rw [Z,zero_mul,V]
  · unfold forecast
    field_simp [Z] <;> ring

/-- Actual tower on a common trace contained in the physical predecessor
prefix, for a finite original arm law. -/
theorem exact_common_prefix_tower (law : Ω→ℝ) (pre : Ω→P) (isOmitted : Ω→Bool)
    (forget : P→C) (c : C) (N0 : ∀ x,0≤law x) :
    (∑ x,commonJoint law (forget ∘ pre) c x*forecast law pre isOmitted (pre x))=
      bitMass law (forget ∘ pre) isOmitted c true := by
  classical
  let f : Ω→ℝ := fun x=>commonJoint law (forget ∘ pre) c x*forecast law pre isOmitted (pre x)
  let g : Ω→ℝ := fun x=>if (forget ∘ pre) x=c ∧ isOmitted x=true then law x else 0
  have map : (Finset.univ : Finset Ω).toSet.MapsTo pre (Finset.univ : Finset P) := by simp
  have F := Finset.sum_fiberwise_of_maps_to map f
  have G := Finset.sum_fiberwise_of_maps_to map g
  change (∑ x,f x)=∑ x,g x
  rw [←F,←G]
  apply Finset.sum_congr rfl
  intro k _
  by_cases H : forget k=c
  · have P : (∑ x∈Finset.univ.filter (fun x=>pre x=k),law x)=prefixMass law pre k := by
      rw [Finset.sum_filter]
      rfl
    have Q : (∑ x∈Finset.univ.filter (fun x=>pre x=k), if isOmitted x=true then law x else 0)=
        bitMass law pre isOmitted k true := by
      rw [Finset.sum_filter]
      unfold bitMass
      apply Finset.sum_congr rfl
      intro x _
      by_cases L : pre x=k <;> simp [L]
    calc
      _ = ∑ x∈Finset.univ.filter (fun x=>pre x=k), law x*forecast law pre isOmitted k := by
        apply Finset.sum_congr rfl
        intro x hx
        have Fx := (Finset.mem_filter.mp hx).2
        simp [f,commonJoint,Function.comp_apply,Fx,H]
      _ = prefixMass law pre k*forecast law pre isOmitted k := by rw [←Finset.sum_mul,P]
      _ = bitMass law pre isOmitted k true := prefix_mass_times_forecast law pre isOmitted k N0
      _ = _ := by
        rw [←Q]
        apply Finset.sum_congr rfl
        intro x hx
        have Fx := (Finset.mem_filter.mp hx).2
        simp [g,Function.comp_apply,Fx,H]
  · have S : (∑ x∈Finset.univ.filter (fun x=>pre x=k),f x)=0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have Fx := (Finset.mem_filter.mp hx).2
      simp [f,commonJoint,Function.comp_apply,Fx,H]
    have T : (∑ x∈Finset.univ.filter (fun x=>pre x=k),g x)=0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have Fx := (Finset.mem_filter.mp hx).2
      simp [g,Function.comp_apply,Fx,H]
    exact S.trans T.symm

theorem common_cell_mean_is_original_coarse_forecast (law : Ω→ℝ) (pre : Ω→P)
    (isOmitted : Ω→Bool) (forget : P→C) (c : C) (x0 : Ω) (N0 : ∀ x,0≤law x)
    (Support : 0<commonMass law (forget ∘ pre) c) :
    oneMean (commonLaw law (forget ∘ pre) x0) (fun _ x=>forecast law pre isOmitted (pre x)) c=
      forecast law (forget ∘ pre) isOmitted c := by
  unfold oneMean
  simp only [commonLaw,if_neg Support.ne']
  simp_rw [div_mul_eq_mul_div]
  rw [←Finset.sum_div,exact_common_prefix_tower law pre isOmitted forget c N0]
  rfl

end Tower
end FranklV22YZLateS30LiteralPrefix
#print axioms FranklV22YZLateS30LiteralPrefix.common_cell_mean_is_original_coarse_forecast
