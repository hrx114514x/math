import Suite.MatroidV10RefinementMinimal
import Suite.MatroidV10DirectSumGlue

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [Fintype E] [DecidableEq E]

/-- A genuine simultaneous chain refinement is an admissible replacement.
    Hence the second minimality yields actual direct-sum rank decomposition
    of every original color, rather than a claim that the law survived an
    arbitrary change of rank. -/
theorem refinement_is_original_rank
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (x : E → ℝ) (hx : x ∈ commonRankSet r) (hpos : ∀ e, 0 < x e)
    (hMin : ∀ T : C → Finset E → ℕ, FiniteRankAxioms T → x ∈ commonRankSet T →
      (∀ c S, T c S = S.card → r c S = S.card) → T = r)
    (n : C → ℕ) (chain : C → ℕ → Finset E) (hChain : ∀ c, Monotone (chain c))
    (part : ∀ c, E → Fin (n c))
    (hPart : ∀ c e, e ∈ chain c ((part c e).val+1) \ chain c (part c e).val)
    (htight : ∀ c (b : Fin (n c)), rankLoad x (chain c b.val) = r c (chain c b.val)) :
    ∀ c S, r c S = splitRank (r c) (fun b : Fin (n c) => chain c b.val) (part c) S := by
  classical
  let T (c : C) := splitRank (r c) (fun b : Fin (n c) => chain c b.val) (part c)
  have hT (c : C) := splitRank_basic_axioms (r c)
    (fun b : Fin (n c) => chain c b.val) (part c) (hr.mono c) (hr.submod c) (hr.step c)
  have hxT : x ∈ commonRankSet T := by
    refine ⟨hx.1,?_⟩
    intro c F
    apply splitRank_preserves_feasibility (r c) _ (part c) x (hr.mono c) (hx.2 c) (htight c)
    intro b e h
    have hd := (Finset.mem_sdiff.mp (hPart c e)).2
    simpa [h] using hd
  have hsingle (c : C) (e : E) : T c {e} = 1 := by
    have hu : T c {e} ≤ 1 := by simpa using (hT c).2.1 {e}
    have hv : x e ≤ T c {e} := by simpa [rankLoad] using hxT.2 c {e}
    have hh : (0 : ℝ) < T c {e} := (hpos e).trans_le hv
    have hlt : 0 < T c {e} := by exact_mod_cast hh
    omega
  have hAll : FiniteRankAxioms T :=
    ⟨fun c => (hT c).1, fun c => (hT c).2.1, hsingle, fun c => (hT c).2.2.1,
      fun c => (hT c).2.2.2⟩
  have hGlue (c : C) (S : Finset E) (h : T c S = S.card) : r c S = S.card :=
    splitRank_chain_independence (r c) (hr.cardLe c) (hr.mono c) (hr.submod c)
      (hr.step c) (n c) (chain c) (hChain c) (part c) (hPart c) S h
  have hh := hMin T hAll hxT hGlue
  intro c S
  exact congrFun (congrFun hh.symm c) S

#print axioms refinement_is_original_rank
end
end MatroidBounds
