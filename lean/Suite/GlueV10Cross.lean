import Suite.Glue55ExtremeSupport

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0

variable {A₁ A₂ B₁ B₂ : Type}
abbrev Part (A₁ A₂ : Type) := Option (A₁ ⊕ A₂)
def side : Part A₁ A₂ → Option Bool
  | none => none
  | some (.inl _) => some false
  | some (.inr _) => some true
@[simp] theorem side_none (a : Part A₁ A₂) : side a = none ↔ a = none := by
  rcases a with _|(_|_) <;> simp [side]

abbrev Coord (A₁ A₂ B₁ B₂ : Type) := Part A₁ A₂ × Part B₁ B₂
abbrev M (A₁ A₂ B₁ B₂ : Type) :=
  Matrix (Coord A₁ A₂ B₁ B₂) (Coord A₁ A₂ B₁ B₂) ℂ

abbrev p : Coord A₁ A₂ B₁ B₂ := (none, none)
def rect (i : Bool) (x : Coord A₁ A₂ B₁ B₂) : Prop :=
  (x.1 = none ∨ side x.1 = some i) ∧ (x.2 = none ∨ side x.2 = some i)
def priv (i : Bool) (x : Coord A₁ A₂ B₁ B₂) : Prop := rect i x ∧ x ≠ p

theorem rect_inter (x : Coord A₁ A₂ B₁ B₂) (h : rect false x) (k : rect true x) :
    x = p := by
  rcases x with ⟨a,b⟩
  simp only [rect] at h k
  have ha : a = none := by
    rcases h.1 with hh|hh
    · exact hh
    rcases k.1 with kk|kk
    · exact kk
    simp_all
  have hb : b = none := by
    rcases h.2 with hh|hh
    · exact hh
    rcases k.2 with kk|kk
    · exact kk
    simp_all
  simp [ha,hb]

def aft (Z : M A₁ A₂ B₁ B₂) : M A₁ A₂ B₁ B₂ :=
  fun x y => Z (y.1,x.2) (x.1,y.2)
@[simp] theorem aft_invol (Z : M A₁ A₂ B₁ B₂) : aft (aft Z) = Z := rfl

theorem aft_herm {Z : M A₁ A₂ B₁ B₂} (h : Z.IsHermitian) : (aft Z).IsHermitian := by
  ext x y
  exact congrFun (congrFun h (y.1,x.2)) (x.1,y.2)

def supported (i : Bool) (U : Submodule ℂ (Coord A₁ A₂ B₁ B₂ → ℂ)) : Prop :=
  ∀ v ∈ U, ∀ x, ¬ rect i x → v x = 0
def column (Z : M A₁ A₂ B₁ B₂) (j : Coord A₁ A₂ B₁ B₂) := fun x => Z x j
def prodv (a : Part A₁ A₂ → ℂ) (b : Part B₁ B₂ → ℂ) :
    Coord A₁ A₂ B₁ B₂ → ℂ := fun x => a x.1 * b x.2

theorem cross_row_zero {a : Part A₁ A₂} {b : Part B₁ B₂}
    (ha : side a = some false) (hb : side b = some true) :
    ¬ rect false (a,b) ∧ ¬ rect true (a,b) := by
  have a0 : a ≠ none := by intro h; simp [h,side] at ha
  have b0 : b ≠ none := by intro h; simp [h,side] at hb
  simp [rect,a0,b0,ha,hb]

theorem cross_row_zero_rev {a : Part A₁ A₂} {b : Part B₁ B₂}
    (ha : side a = some true) (hb : side b = some false) :
    ¬ rect false (a,b) ∧ ¬ rect true (a,b) := by
  have a0 : a ≠ none := by intro h; simp [h,side] at ha
  have b0 : b ≠ none := by intro h; simp [h,side] at hb
  simp [rect,a0,b0,ha,hb]

theorem summand_invisible {U V : Submodule ℂ (Coord A₁ A₂ B₁ B₂ → ℂ)}
    {i : Bool} {x : Coord A₁ A₂ B₁ B₂}
    (hU : supported i U) (hV : supported (!i) V)
    {f : Coord A₁ A₂ B₁ B₂ → ℂ} (hf : f ∈ U ⊔ V)
    (hx : ¬ rect i x) (hy : ¬ rect (!i) x) : f x = 0 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hf
  change u x + v x = 0
  rw [hU _ hu _ hx,hV _ hv _ hy,add_zero]

theorem summand_eq_on_private {U V : Submodule ℂ (Coord A₁ A₂ B₁ B₂ → ℂ)}
    {f : Coord A₁ A₂ B₁ B₂ → ℂ}
    (hV : supported true V) (hf : f ∈ U ⊔ V) :
    ∃ u ∈ U, ∀ x, priv false x → u x = f x := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hf
  refine ⟨u,hu,fun x hx => ?_⟩
  have hv0 : v x = 0 := hV _ hv _ fun q => hx.2 (rect_inter _ hx.1 q)
  change u x = u x + v x
  rw [hv0,add_zero]

/-- If each column belongs to the sum of supports of the two rectangles
in both partial transpose orientations, a cross entry can survive the
outside-row test only on the two common-coordinate axes. -/
theorem cross_only_axes {Z : M A₁ A₂ B₁ B₂} (hZ : Z.IsHermitian)
    {U V : Submodule ℂ (Coord A₁ A₂ B₁ B₂ → ℂ)}
    (hU : supported false U) (hV : supported true V)
    (ht : ∀ j, column (aft Z) j ∈ U ⊔ V)
    {x y : Coord A₁ A₂ B₁ B₂} (hx : priv false x) (hy : priv true y)
    (hz : Z x y ≠ 0) :
    (x.1 = none ∧ y.1 = none) ∨ (x.2 = none ∧ y.2 = none) := by
  classical
  have row (j k : Coord A₁ A₂ B₁ B₂) (hj : ¬ rect false j) (hk : ¬ rect true j) :
      aft Z j k = 0 :=
    summand_invisible (i := false) (x := j) (f := column (aft Z) k) hU hV (ht k) hj hk
  have n₁ : x.1 = none ∨ y.2 = none := by
    by_contra! h
    obtain ⟨hr,hs⟩ := cross_row_zero (hx.1.1.resolve_left h.1) (hy.1.2.resolve_left h.2)
    have hh : Z y x = 0 := row _ (y.1,x.2) hr hs
    exact hz (by rw [← congrFun (congrFun hZ x) y,Matrix.conjTranspose_apply,hh,star_zero])
  have n₂ : y.1 = none ∨ x.2 = none := by
    by_contra! h
    obtain ⟨hr,hs⟩ := cross_row_zero_rev (hy.1.1.resolve_left h.1) (hx.1.2.resolve_left h.2)
    exact hz (row _ (x.1,y.2) hr hs)
  have xne : ¬ (x.1 = none ∧ x.2 = none) := by
    rintro ⟨hh,hk⟩; exact hx.2 (Prod.ext hh hk)
  have yne : ¬ (y.1 = none ∧ y.2 = none) := by
    rintro ⟨hh,hk⟩; exact hy.2 (Prod.ext hh hk)
  tauto

#print axioms cross_only_axes
end LeanSuite.GlueV10
