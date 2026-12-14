import Suite.PPTV15Telescoping
import Mathlib.LinearAlgebra.Span.Basic

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
set_option maxHeartbeats 600000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
noncomputable section
variable {A B F Q : Type} [Fintype B]

def pureTensor {k : ℕ} (u : Fin k → A → ℂ) : Tensor (Fin k) A :=
  fun x => ∏ i, u i (x i)

def diffSpace (α : A → ℂ) (c : Q → A → ℂ) : Submodule ℂ (A → ℂ) :=
  Submodule.span ℂ (Set.range (fun q => α-c q))

def prefixSplice {k : ℕ} {D : Submodule ℂ (A → ℂ)} (d : Fin k → D)
    (α : A → ℂ) (j : Fin k) : (A → ℂ) →ₗ[ℂ] Tensor (Fin k) A where
  toFun u x := (∏ i ∈ Finset.univ.erase j,
    if i.val<j.val then (d i).val (x i) else α (x i)) * u (x j)
  map_add' u v := by
    ext x; simp only [Pi.add_apply,mul_add]
  map_smul' c u := by
    ext x
    change _ * (c*u (x j)) = c * (_ * u (x j))
    ring

def liftedFirst {k : ℕ} (D : Submodule ℂ (A → ℂ)) (α : A → ℂ) (j : Fin k)
    (U : Submodule ℂ (A → ℂ)) : Submodule ℂ (Tensor (Fin k) A) :=
  ⨆ d : Fin k → D, U.map (prefixSplice d α j)

def terminalFirst (k : ℕ) (D : Submodule ℂ (A → ℂ)) : Submodule ℂ (Tensor (Fin k) A) :=
  Submodule.span ℂ (Set.range (fun d : Fin k → D => pureTensor (fun i => (d i).val)))

theorem prefixSplice_eval {k : ℕ} (α : A → ℂ) (u : Fin k → A → ℂ)
    {D : Submodule ℂ (A → ℂ)} (d : Fin k → D) (hd : ∀ i, (d i).val = α-u i)
    (j : Fin k) (x : Fin k → A) :
    (prefixSplice d α j (u j)) x = ∏ i, prefixWord (fun i => α (x i)) (fun i => u i (x i)) j i := by
  change (∏ i ∈ Finset.univ.erase j,
    if i.val<j.val then (d i).val (x i) else α (x i)) * u j (x j) = _
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    have h : i ≠ j := Finset.ne_of_mem_erase hi
    simp [prefixWord,hd,h]
  · simp [prefixWord]

/-- Exact anchor restoration on arbitrary tensors, including entangled
Bob vectors. The prefix lift uses the span of all product choices from
the difference space; the terminal lift uses that space in every slot.
The original scalar telescoping identity is instantiated pointwise and
the activated memberships are proved via the actual slice operators. -/
theorem restore_common_anchor_exact (k : ℕ)
    (α : A → ℂ) (c : Q → A → ℂ)
    (U : F → Submodule ℂ (A → ℂ)) (P : F → Matrix B B ℂ)
    (cover : ∀ z : B → ℂ, z ≠ 0 →
      ∃ q : Q, c q ∈ ⨆ h, ⨆ (_ : P h *ᵥ z ≠ 0), U h)
    (y : Tensor (Fin k) B) (hy : y ≠ 0) :
    pureTensor (fun _ : Fin k => α) ∈
      (⨆ j : Fin k, ⨆ h : F, ⨆ (_ : slotAct j (P h) y ≠ 0),
        liftedFirst (diffSpace α c) α j (U h)) ⊔ terminalFirst k (diffSpace α c) := by
  classical
  let D := diffSpace α c
  let M : Submodule ℂ (Tensor (Fin k) A) :=
    ⨆ j : Fin k, ⨆ h : F, ⨆ (_ : slotAct j (P h) y ≠ 0), liftedFirst D α j (U h)
  have each (j : Fin k) : ∃ q : Q, c q ∈ ⨆ h : F, ⨆ (_ : slotAct j (P h) y ≠ 0), U h := by
    obtain ⟨x,hx⟩ := exists_nonzero_slice j y hy
    obtain ⟨q,hq⟩ := cover _ hx
    refine ⟨q,?_⟩
    have hh : (⨆ h, ⨆ (_ : P h *ᵥ slice j x y ≠ 0), U h) ≤
        ⨆ h, ⨆ (_ : slotAct j (P h) y ≠ 0), U h := by
      apply iSup_le
      intro h
      apply iSup_le
      intro ha
      exact le_iSup_of_le h (le_iSup_of_le (active_of_slice j x _ y ha) le_rfl)
    exact hh hq
  choose q hq using each
  let d (i : Fin k) : D := ⟨α-c (q i),Submodule.subset_span ⟨q i,rfl⟩⟩
  let w (j : Fin k) := prefixSplice d α j (c (q j))
  let e := pureTensor (fun i => (d i).val)
  have hW (j : Fin k) : w j ∈ M := by
    let L := prefixSplice d α j
    have hh : L (c (q j)) ∈ (⨆ h : F, ⨆ (_ : slotAct j (P h) y ≠ 0), U h).map L :=
      ⟨_,hq j,rfl⟩
    simp_rw [Submodule.map_iSup] at hh
    have inc : (⨆ h : F, ⨆ (_ : slotAct j (P h) y ≠ 0), (U h).map L) ≤ M := by
      apply iSup_le
      intro h
      apply iSup_le
      intro ih
      refine le_iSup_of_le j (le_iSup_of_le h (le_iSup_of_le ih ?_))
      exact le_iSup_of_le d le_rfl
    exact inc hh
  have he : e ∈ terminalFirst k D := Submodule.subset_span ⟨d,rfl⟩
  have eq : pureTensor (fun _ : Fin k => α) = (∑ j, w j)+e := by
    funext x
    simp only [pureTensor,Pi.add_apply,Finset.sum_apply,e]
    have ht := actual_tensor_telescoping k (fun i => α (x i)) (fun i => c (q i) (x i))
    simpa only [w,prefixSplice_eval α (fun i => c (q i)) d (fun _ => rfl),
      Submodule.coe_mk,d,Pi.sub_apply] using ht
  rw [eq]
  apply Submodule.mem_sup.mpr
  exact ⟨_,Submodule.sum_mem M (fun j _ => hW j),_,he,rfl⟩

#print axioms restore_common_anchor_exact
end
end LeanSuite.PPTSlot
