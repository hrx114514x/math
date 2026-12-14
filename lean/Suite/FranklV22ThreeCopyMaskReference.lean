import Mathlib.Tactic
namespace FranklV22ThreeCopyMaskReference
noncomputable section
inductive MaskTree
| leaf
| branch (coin : ℝ) (no yes : MaskTree)
def MaskTree.leaves (t : MaskTree) : List ℝ :=
  match t with
  | .leaf => [1]
  | .branch c x y => (x.leaves.map ((1-c)*·)) ++ (y.leaves.map (c*·))
def MaskTree.proper (t : MaskTree) : Prop :=
  match t with
  | .leaf => True
  | .branch c x y => (0 ≤ c ∧ c ≤ 1) ∧ x.proper ∧ y.proper
private theorem list_scale_sum (a : ℝ) (s : List ℝ) :
    (s.map (a*·)).sum = a*s.sum := by
  induction s with
  | nil => simp
  | cons x s ih => simp [ih,mul_add]
theorem leaves_sum (t : MaskTree) : t.leaves.sum = 1 := by
  induction t with
  | leaf => simp [MaskTree.leaves]
  | branch c x y hx hy => simp [MaskTree.leaves, List.sum_append, list_scale_sum,hx,hy]
theorem nonneg_leaf (t : MaskTree) (h : t.proper) (z : ℝ) (hz : z ∈ t.leaves) :
    0 ≤ z := by
  induction t generalizing z with
  | leaf => simp [MaskTree.leaves] at hz; simp [hz]
  | branch c x y hx hy =>
    simp only [MaskTree.leaves,List.mem_append,List.mem_map] at hz
    rcases hz with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · exact mul_nonneg (sub_nonneg.mpr h.1.2) (hx h.2.1 u hu)
    · exact mul_nonneg h.1.1 (hy h.2.2 u hu)
theorem actual_marginal {W : Type*} [Fintype W] (p : W → ℝ) (refs : W → MaskTree) :
    ∀ w, ((refs w).leaves.map (p w * ·)).sum = p w := by
  intro w
  rw [list_scale_sum, leaves_sum, mul_one]
end
end FranklV22ThreeCopyMaskReference
#print axioms FranklV22ThreeCopyMaskReference.actual_marginal
#print axioms FranklV22ThreeCopyMaskReference.nonneg_leaf
