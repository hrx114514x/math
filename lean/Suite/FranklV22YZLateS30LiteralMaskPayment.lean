import Suite.FranklV22YZLateS30LiteralPrefix

namespace FranklV22YZLateS30LiteralPrefix
open Real Set Finset
open scoped BigOperators
open FranklV22YZLateS30RawPayments (bernSupport bernReceipt bernReceipt_nonnegative)

section SupportLaw
variable {Ω P : Type*} [Fintype Ω]

theorem positive_bitMass_has_positive_atom {law : Ω→ℝ} {pre : Ω→P} {isOmitted : Ω→Bool}
    {k : P} {b : Bool} (H : 0<bitMass law pre isOmitted k b) :
    ∃ x, pre x=k ∧ isOmitted x=b ∧ 0<law x := by
  classical
  by_contra! V
  unfold bitMass at H
  have U : (∑ x,if pre x=k ∧ isOmitted x=b then law x else 0)≤0 := by
    apply Finset.sum_nonpos
    intro x _
    split
    · next hx => exact V x hx.1 hx.2
    · exact le_rfl
  exact not_le_of_gt H U

theorem positive_atom_gives_positive_bitMass {law : Ω→ℝ} {pre : Ω→P}
    {isOmitted : Ω→Bool} {k : P} {b : Bool} {x : Ω}
    (P0 : ∀ y,0≤law y) (Hx : pre x=k ∧ isOmitted x=b) (H : 0<law x) :
    0<bitMass law pre isOmitted k b := by
  classical
  unfold bitMass
  have Q := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun y=>if pre y=k ∧ isOmitted y=b then law y else 0)
    (fun y _=>by dsimp only; split <;> simp [P0 y]) (Finset.mem_univ x)
  exact H.trans_le (by simpa only [if_pos Hx] using Q)

theorem support_inherited_by_actual_prefix {p q : Ω→ℝ}
    (P0 : ∀ x,0≤p x) (Q0 : ∀ x,0≤q x) (S : ∀ x,0<p x→0<q x)
    (pre : Ω→P) (isOmitted : Ω→Bool) (k : P) (M : 0<prefixMass p pre k) :
    bernSupport (forecast p pre isOmitted k) (forecast q pre isOmitted k) := by
  have E := prefixMass_split q pre isOmitted k
  have A := bitMass_nonneg q pre isOmitted k true Q0
  have B := bitMass_nonneg q pre isOmitted k false Q0
  constructor
  · intro H
    have X : 0<bitMass p pre isOmitted k true := by
      simpa only [zero_mul] using (lt_div_iff₀ M).mp H
    obtain ⟨x,hx,xb,X0⟩ := positive_bitMass_has_positive_atom X
    have G := positive_atom_gives_positive_bitMass Q0 ⟨hx,xb⟩ (S x X0)
    exact div_pos G (by linarith only [E,G,B])
  · intro H
    have X : bitMass p pre isOmitted k true<prefixMass p pre k := (div_lt_one M).mp H
    have Y : 0<bitMass p pre isOmitted k false := by
      linarith only [X,prefixMass_split p pre isOmitted k]
    obtain ⟨x,hx,xb,X0⟩ := positive_bitMass_has_positive_atom Y
    have G := positive_atom_gives_positive_bitMass Q0 ⟨hx,xb⟩ (S x X0)
    have Q : 0<prefixMass q pre k := by linarith only [E,G,A]
    exact (div_lt_one Q).2 (by linarith only [E,G])

theorem actual_prefix_divergence_against_support_law_nonnegative [Fintype P]
    {p q : Ω→ℝ} (P0 : ∀ x,0≤p x) (Q0 : ∀ x,0≤q x)
    (S : ∀ x,0<p x→0<q x) (pre : Ω→P) (isOmitted : Ω→Bool) :
    0≤bernReceipt (prefixMass p pre) (forecast p pre isOmitted) (forecast q pre isOmitted) := by
  apply bernReceipt_nonnegative
  · intro k
    rw [prefixMass_split p pre isOmitted k]
    exact add_nonneg (bitMass_nonneg p pre isOmitted k true P0)
      (bitMass_nonneg p pre isOmitted k false P0)
  · intro k H
    exact ⟨forecast_domain p pre isOmitted k P0,forecast_domain q pre isOmitted k Q0,
      support_inherited_by_actual_prefix P0 Q0 S pre isOmitted k H⟩

noncomputable def realizedPosteriorLikelihood (law : Ω→ℝ) (pre : Ω→P)
    (bit : Ω→Bool) (x : Ω) :=
  bitMass law pre bit (pre x) (bit x)/prefixMass law pre (pre x)

theorem realizedPosteriorLikelihood_positive (law : Ω→ℝ) (pre : Ω→P)
    (bit : Ω→Bool) (P0 : ∀ x,0≤law x) {x : Ω} (H : 0<law x) :
    0<realizedPosteriorLikelihood law pre bit x := by
  have A := positive_atom_gives_positive_bitMass (pre:=pre) (isOmitted:=bit) P0
    (k:=pre x) (b:=bit x) ⟨rfl,rfl⟩ H
  have E := prefixMass_split law pre bit (pre x)
  have B := bitMass_nonneg law pre bit (pre x) (!(bit x)) P0
  unfold realizedPosteriorLikelihood
  apply div_pos A
  cases Hx : bit x <;> simp only [Hx,Bool.not_false,Bool.not_true] at A B <;>
    linarith only [A,B,E]

variable {A T : Type*} [Fintype T]

/-- Original mask reference template: native original word law times
the actual local posterior likelihood for each observed mask bit. -/
noncomputable def factoredMaskReference (law : Ω→ℝ) (native : A→ℝ) (word : Ω→A)
    (pre : T→Ω→P) (maskBit : T→Ω→Bool) (x : Ω) :=
  native (word x)*(∏ t,realizedPosteriorLikelihood law (pre t) (maskBit t) x)

theorem factoredMaskReference_nonnegative (law : Ω→ℝ) (native : A→ℝ) (word : Ω→A)
    (pre : T→Ω→P) (maskBit : T→Ω→Bool) (P0 : ∀ x,0≤law x)
    (N0 : ∀ a,0≤native a) (x : Ω) :
    0≤factoredMaskReference law native word pre maskBit x := by
  unfold factoredMaskReference
  apply mul_nonneg (N0 (word x))
  apply Finset.prod_nonneg
  intro t _
  unfold realizedPosteriorLikelihood
  apply div_nonneg (bitMass_nonneg law (pre t) (maskBit t) _ _ P0)
  rw [prefixMass_split law (pre t) (maskBit t) (pre t x)]
  exact add_nonneg (bitMass_nonneg law (pre t) (maskBit t) _ true P0)
    (bitMass_nonneg law (pre t) (maskBit t) _ false P0)

theorem factoredMaskReference_support (law : Ω→ℝ) (native : A→ℝ) (word : Ω→A)
    (pre : T→Ω→P) (maskBit : T→Ω→Bool) (P0 : ∀ x,0≤law x)
    (ActualNative : ∀ x,0<law x→0<native (word x)) (x : Ω) (H : 0<law x) :
    0<factoredMaskReference law native word pre maskBit x := by
  unfold factoredMaskReference
  apply mul_pos (ActualNative x H)
  exact Finset.prod_pos fun t _=>realizedPosteriorLikelihood_positive law (pre t) (maskBit t) P0 H

/-- Nonnegative late mask next-bit divergence on the actual revealed
prefix. A native word remains supported by the original family; the
local realized mask likelihoods and reference support are derived. -/
theorem actual_mask_prefix_divergence_nonnegative {J : Type*} [Fintype J]
    (law : Ω→ℝ) (native : A→ℝ) (word : Ω→A)
    (pre : T→Ω→P) (maskBit : T→Ω→Bool) (readPrefix : Ω→J) (readBit : Ω→Bool)
    (P0 : ∀ x,0≤law x) (N0 : ∀ a,0≤native a)
    (ActualNative : ∀ x,0<law x→0<native (word x)) :
    0≤bernReceipt (prefixMass law readPrefix) (forecast law readPrefix readBit)
      (forecast (factoredMaskReference law native word pre maskBit) readPrefix readBit) := by
  apply actual_prefix_divergence_against_support_law_nonnegative P0
  · exact factoredMaskReference_nonnegative law native word pre maskBit P0 N0
  · exact factoredMaskReference_support law native word pre maskBit P0 ActualNative

end SupportLaw
end FranklV22YZLateS30LiteralPrefix
#print axioms FranklV22YZLateS30LiteralPrefix.actual_mask_prefix_divergence_nonnegative

namespace FranklV22YZLateS30LiteralPrefix
open Real Set Finset
open scoped BigOperators
open FranklV22YZLateS30RawPayments (bernReceipt)

section OriginalMask
variable {G H Ω T P J : Type*} [DecidableEq G] [Fintype Ω] [Fintype T] [Fintype J]

def originalCommonUnion {F : Finset (Finset G)}
    (UC : ∀ x∈F,∀ y∈F,x∪y∈F) (x y : OriginalWord F) : OriginalWord F :=
  ⟨x.val∪y.val,UC x.val x.property y.val y.property⟩

/-- The copied trace is literal when the two common completions share
that original prefix. -/
theorem copy_prefix_of_original_common_union {F : Finset (Finset G)}
    (UC : ∀ x∈F,∀ y∈F,x∪y∈F) (x y : OriginalWord F) (places : H→G)
    (C : originalPrefix places x=originalPrefix places y) :
    originalPrefix places (originalCommonUnion UC x y)=originalPrefix places x := by
  funext j
  have H := congrFun C j
  by_cases L : places j∈x.val <;> by_cases R : places j∈y.val <;>
    simp [originalPrefix,originalCommonUnion,Finset.mem_union,L,R] at H ⊢

/-- No arbitrary native support premise: the original high-word reference
is exactly the image of the original uniform family, and the actual
common word is an original support word (for example the common union
above). This is the physical nonnegativity of a late mask KL after
retaining its actual reveal-prefix and posterior contexts. -/
theorem actual_original_family_mask_prefix_nonnegative
    (F : Finset (Finset G)) (FN : F.Nonempty)
    (law : Ω→ℝ) (word : Ω→OriginalWord F) (places : H→G)
    (maskContext : T→Ω→P) (maskBit : T→Ω→Bool)
    (readPrefix : Ω→J) (readBit : Ω→Bool) (L0 : ∀ x,0≤law x) :
    let native := prefixMass (originalUniform (F:=F)) (originalPrefix places)
    let wordHigh := fun x=>originalPrefix places (word x)
    0≤bernReceipt (prefixMass law readPrefix) (forecast law readPrefix readBit)
      (forecast (factoredMaskReference law native wordHigh maskContext maskBit) readPrefix readBit) := by
  dsimp only
  let orig : OriginalWord F→ℝ := originalUniform
  have P0 (x : OriginalWord F) : 0<orig x := by
    exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr FN))
  let high := originalPrefix (F:=F) places
  have N0 (q : H→Bool) : 0≤prefixMass orig high q := by
    classical
    unfold prefixMass
    exact Finset.sum_nonneg fun x _=>by split <;> simp [(P0 x).le]
  exact actual_mask_prefix_divergence_nonnegative law (prefixMass orig high)
    (fun x=>high (word x)) maskContext maskBit readPrefix readBit L0 N0
    (fun x _=>prefixMass_positive_of_word orig high P0 (word x))

end OriginalMask
end FranklV22YZLateS30LiteralPrefix
#print axioms FranklV22YZLateS30LiteralPrefix.copy_prefix_of_original_common_union
#print axioms FranklV22YZLateS30LiteralPrefix.actual_original_family_mask_prefix_nonnegative
