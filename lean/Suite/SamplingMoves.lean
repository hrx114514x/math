import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! Validity of the actual candidate operations in FKS sampling §3, for a
finite hypergraph through its reflexive symmetric conflict relation. The
candidate list's uniform positive price gain is a separate statement. -/

namespace LeanSuite.SamplingMoves

variable {E : Type*} [DecidableEq E]
variable (c : E → E → Prop) [DecidableRel c]

def IsMatching (S : Finset E) : Prop :=
  ∀ ⦃e : E⦄, e ∈ S → ∀ ⦃f : E⦄, f ∈ S → e ≠ f → ¬ c e f

theorem matching_mono {S T : Finset E} (h : S ⊆ T) (hT : IsMatching c T) :
    IsMatching c S := fun _ he _ hf hne => hT (h he) (h hf) hne

/-- Add a matching U, removing exactly the conflicting labels from S first. -/
def insertMove (S U : Finset E) : Finset E :=
  S.filter (fun e => ∀ f ∈ U, ¬ c e f) ∪ U

theorem insertMove_matching {S U : Finset E}
    (hsym : Symmetric c) (hS : IsMatching c S) (hU : IsMatching c U) :
    IsMatching c (insertMove c S U) := by
  intro e he f hf hne
  rcases Finset.mem_union.mp he with he | he <;>
    rcases Finset.mem_union.mp hf with hf | hf
  · exact hS (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 hne
  · exact (Finset.mem_filter.mp he).2 f hf
  · exact fun h => (Finset.mem_filter.mp hf).2 e he (hsym h)
  · exact hU he hf hne

/-- The two copies of an edge in the two projections are distinct vertices. -/
def swapAdj (SH TH : Finset E) : Sum E E → Sum E E → Prop
  | .inl e, .inr f => e ∈ SH ∧ f ∈ TH ∧ c e f
  | .inr f, .inl e => e ∈ SH ∧ f ∈ TH ∧ c e f
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False

noncomputable def swapLeft (SH TH : Finset E) (x : Sum E E) : Finset E := by
  classical
  exact SH.filter (fun e => Relation.ReflTransGen (swapAdj c SH TH) x (.inl e))

noncomputable def swapRight (SH TH : Finset E) (x : Sum E E) : Finset E := by
  classical
  exact TH.filter (fun e => Relation.ReflTransGen (swapAdj c SH TH) x (.inr e))

theorem no_high_blocker_crosses {SH TH : Finset E} {x : Sum E E} {e f : E}
    (he : e ∈ SH) (hnot : e ∉ swapLeft c SH TH x)
    (hf : f ∈ swapRight c SH TH x) : ¬ c e f := by
  intro h
  classical
  unfold swapLeft at hnot
  unfold swapRight at hf
  have hr := (Finset.mem_filter.mp hf).2
  exact hnot (Finset.mem_filter.mpr ⟨he, hr.tail
    (show swapAdj c SH TH (.inr f) (.inl e) from ⟨he, (Finset.mem_filter.mp hf).1, h⟩)⟩)

noncomputable def flipMove (S SH TH : Finset E) (x : Sum E E) : Finset E :=
  insertMove c (S \ swapLeft c SH TH x) (swapRight c SH TH x)

/-- Every prescribed component flip and the optional following insertion
is again a matching. No assumption about prices or degree enters. -/
theorem flipMove_matching {S T SH TH : Finset E} (x : Sum E E)
    (hsym : Symmetric c) (hS : IsMatching c S) (hT : IsMatching c T)
    (hTH : TH ⊆ T) :
    IsMatching c (flipMove c S SH TH x) := by
  classical
  apply insertMove_matching c hsym
  · exact matching_mono c Finset.sdiff_subset hS
  · apply matching_mono c _ hT
    unfold swapRight
    exact (Finset.filter_subset _ _).trans hTH

/-- All high labels outside the outgoing component are retained untouched;
only low blockers of newly inserted edges can be erased beyond that flip. -/
theorem outside_high_retained {S SH TH : Finset E} (x : Sum E E)
    (hSH : SH ⊆ S) {e : E} (he : e ∈ SH) (hnot : e ∉ swapLeft c SH TH x) :
    e ∈ flipMove c S SH TH x := by
  classical
  apply Finset.mem_union_left
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_sdiff.mpr ⟨hSH he,hnot⟩,
    fun f hf => no_high_blocker_crosses c he hnot hf⟩

/-- In particular the draft's optional one- or three-edge insertion after
a valid flip is legal when the incoming labels are pairwise disjoint. -/
theorem insertion_after_flip_matching {S T SH TH U : Finset E} (x : Sum E E)
    (hsym : Symmetric c) (hS : IsMatching c S) (hT : IsMatching c T)
    (hTH : TH ⊆ T) (hU : IsMatching c U) :
    IsMatching c (insertMove c (flipMove c S SH TH x) U) :=
  insertMove_matching c hsym (flipMove_matching c x hsym hS hT hTH) hU

open scoped BigOperators

def blockers (S : Finset E) (e : E) : Finset E :=
  S.filter (fun f => c f e)

def price (h : E → ℝ) (S : Finset E) : ℝ := ∑ e ∈ S, h e

/-- The pivot is counted only once when inserting two clients. Thus the
joint price increase saves at least its price against the sum of the two
unilateral losses, exactly as in the robust partition argument of §4. -/
theorem two_client_joint_gain
    (h : E → ℝ) (hpos : ∀ e, 0 ≤ h e) (hrefl : Reflexive c)
    {S : Finset E} {e f pivot : E} (hef : e ≠ f)
    (hpe : pivot ∈ blockers c S e) (hpf : pivot ∈ blockers c S f) :
    price h S + h e + h f - price h (blockers c S e) -
      price h (blockers c S f) + h pivot ≤
      price h (insertMove c S {e,f}) := by
  let kept := S.filter (fun x => ∀ y ∈ ({e,f} : Finset E), ¬ c x y)
  let be := blockers c S e
  let bf := blockers c S f
  have hkept (x : E) : x ∈ kept ↔ x ∈ S ∧ ¬c x e ∧ ¬c x f := by
    simp [kept, Finset.mem_filter]
  have hbe (x : E) : x ∈ be ↔ x ∈ S ∧ c x e := by
    simp [be, blockers]
  have hbf (x : E) : x ∈ bf ↔ x ∈ S ∧ c x f := by
    simp [bf, blockers]
  have hcover : kept ∪ (be ∪ bf) = S := by
    ext x
    simp only [Finset.mem_union, hkept, hbe, hbf]
    by_cases h₁ : c x e <;> by_cases h₂ : c x f <;> simp [h₁,h₂]
  have hdisj : Disjoint kept (be ∪ bf) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxab
    obtain ⟨_, hxe,hxf⟩ := (hkept x).mp hx
    rcases Finset.mem_union.mp hxab with hxab | hxab
    · exact hxe ((hbe x).mp hxab).2
    · exact hxf ((hbf x).mp hxab).2
  have hnew : Disjoint kept ({e,f} : Finset E) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxab
    obtain ⟨_, hxe,hxf⟩ := (hkept x).mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxab
    rcases hxab with rfl | rfl
    · exact hxe (hrefl _)
    · exact hxf (hrefl _)
  have hsplit : price h S = price h kept + price h (be ∪ bf) := by
    rw [← hcover]
    exact Finset.sum_union hdisj
  have hpair : price h (insertMove c S {e,f}) = price h kept + h e + h f := by
    change price h (kept ∪ {e,f}) = _
    rw [price, Finset.sum_union hnew]
    have hsum : price h ({e,f} : Finset E) = h e + h f := by
      simp [price, Finset.sum_insert, hef]
    change price h kept + price h ({e,f} : Finset E) = _
    rw [hsum]
    ring
  have hinc : price h (be ∪ bf) + price h (be ∩ bf) = price h be + price h bf :=
    Finset.sum_union_inter
  have hlo : h pivot ≤ price h (be ∩ bf) :=
    Finset.single_le_sum (fun i _ => hpos i) (Finset.mem_inter.mpr ⟨hpe,hpf⟩)
  change price h S + h e + h f - price h be - price h bf + h pivot ≤ _
  linarith only [hsplit,hpair,hinc,hlo]

/-- Any two distinct clients sharing a pivot must conflict if their claimed
joint surplus would violate the tested no-improvement inequality. This is
the strict/tied exchange-clique implication, with the inequalities exposed
so that the concrete numerical tolerances can be substituted. -/
theorem pairwise_conflict_of_surplus
    (h : E → ℝ) (hpos : ∀ e, 0 ≤ h e) (hrefl : Reflexive c)
    {S : Finset E} {e f pivot : E} {slack : ℝ} (hef : e ≠ f)
    (hpe : pivot ∈ blockers c S e) (hpf : pivot ∈ blockers c S f)
    (hsurplus : slack < h e + h f - price h (blockers c S e) -
       price h (blockers c S f) + h pivot)
    (htest : ¬ c e f → price h (insertMove c S {e,f}) ≤ price h S + slack) :
    c e f := by
  by_contra hn
  have hlow := two_client_joint_gain c h hpos hrefl hef hpe hpf
  have hhi := htest hn
  linarith only [hlow, hhi, hsurplus]

#print axioms two_client_joint_gain
#print axioms pairwise_conflict_of_surplus
#print axioms insertMove_matching
#print axioms outside_high_retained
#print axioms insertion_after_flip_matching
end LeanSuite.SamplingMoves
