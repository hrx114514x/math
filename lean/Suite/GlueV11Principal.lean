import Suite.GlueV11Marginal

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3000
set_option linter.unusedSectionVars false

section principal
variable {J : Type} [Fintype J]

theorem kernel_on_principal {T : Matrix J J ℂ} (s : J → Prop) [DecidablePred s]
    (hz : ∀ a b, ¬ s b → T a b = 0)
    (hd : (T.submatrix (fun i : {j // s j} => i.val) (fun i : {j // s j} => i.val)).PosDef)
    (v : J → ℂ) (hv : T *ᵥ v = 0) (a : J) (ha : s a) : v a = 0 := by
  classical
  let w : {j // s j} → ℂ := fun j => v j
  let U := T.submatrix (fun i : {j // s j} => i.val) (fun i : {j // s j} => i.val)
  have hu : U *ᵥ w = 0 := by
    funext i
    change (∑ j : {j // s j}, T i.val j.val * v j.val) = 0
    have e : (∑ j ∈ Finset.univ.filter s, T i.val j * v j) =
        (∑ j : {j // s j}, T i.val j.val * v j.val) :=
      Finset.sum_subtype _ (by simp) _
    rw [← e]
    calc
      _ = ∑ j : J, T i.val j * v j := by
        apply Finset.sum_subset (Finset.filter_subset s Finset.univ)
        intro j _ hj
        have hn : ¬ s j := by simpa using hj
        simp [hz _ _ hn]
      _ = 0 := congrFun hv i.val
  have hw : w = 0 := by
    by_contra! hn
    have h := hd.2 w hn
    rw [show (T.submatrix _ _) *ᵥ w = 0 from hu,dotProduct_zero] at h
    exact (lt_irrefl _ h)
  exact congrFun hw ⟨a,ha⟩
end principal

section rectangles
variable {A₁ A₂ B₁ B₂ : Type}
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
variable [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
local notation "A" => Part A₁ A₂
local notation "B" => Part B₁ B₂
local notation "M₀" => M A₁ A₂ B₁ B₂

instance decidableAllowed (i : Bool) (x : A) : Decidable (allowed i x) := by
  unfold allowed
  infer_instance

theorem marginalL_support {X : M₀} {i : Bool} (h : matRect i X)
    (a c : A) (hc : ¬ allowed i c) : marginalL X a c = 0 := by
  unfold marginalL
  apply Finset.sum_eq_zero
  intro b _
  exact h _ _ (Or.inr fun hcb => hc hcb.1)

theorem marginalR_support {X : M₀} {i : Bool} (h : matRect i X)
    (b c : B) (hc : ¬ allowed i c) : marginalR X b c = 0 := by
  unfold marginalR
  apply Finset.sum_eq_zero
  intro a _
  exact h _ _ (Or.inr fun hac => hc hac.2)

noncomputable def seedMarginalL (i : Bool) (X : M₀) :=
  (marginalL X).submatrix (fun a : {x : A // allowed i x} => a.val)
    (fun a : {x : A // allowed i x} => a.val)

noncomputable def seedMarginalR (i : Bool) (X : M₀) :=
  (marginalR X).submatrix (fun b : {x : B // allowed i x} => b.val)
    (fun b : {x : B // allowed i x} => b.val)

/-- Full local rank of a seed is tested on the actual principal marginal
block of its rectangle (the rest of the ambient matrix is zero). -/
theorem fullLocal_of_principal {X : M₀} {i : Bool}
    (hX : matRect i X) (ha : (seedMarginalL i X).PosDef) (hb : (seedMarginalR i X).PosDef) :
    fullLocal X i :=
  ⟨kernel_on_principal (allowed i) (marginalL_support hX) ha,
    kernel_on_principal (allowed i) (marginalR_support hX) hb⟩

theorem local_ranks_from_principal {X₁ X₂ : M₀}
    (H₁ : NormalizedSeed false X₁) (H₂ : NormalizedSeed true X₂)
    (L₁ : (seedMarginalL false X₁).PosDef) (R₁ : (seedMarginalR false X₁).PosDef)
    (L₂ : (seedMarginalL true X₂).PosDef) (R₂ : (seedMarginalR true X₂).PosDef) :
    (marginalL (glue X₁ X₂)).rank = Fintype.card A₁ + Fintype.card A₂ + 1 ∧
    (marginalR (glue X₁ X₂)).rank = Fintype.card B₁ + Fintype.card B₂ + 1 :=
  full_local_ranks_glued H₁ H₂ (fullLocal_of_principal H₁.rect_support L₁ R₁)
    (fullLocal_of_principal H₂.rect_support L₂ R₂)

#print axioms local_ranks_from_principal
end rectangles
end LeanSuite.GlueV10
