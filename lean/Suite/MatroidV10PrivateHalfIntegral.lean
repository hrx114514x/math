import Suite.MatroidV10FractionalTraceKernel
import Suite.MatroidV10CriticalRankSet

namespace MatroidBounds
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E : Type} [Fintype E] [DecidableEq E]

def privatePriceFeasible (adj : E → E → Prop) (unit : Finset E) : Set (E → ℝ) :=
  {u | (∀ e,0≤u e ∧ u e≤1) ∧ (∀ e∈unit,u e=1) ∧
    ∀ e f, adj e f → u e+u f≤1}

/-- The weighted compatible-pair optimization of private_slots §5 has
    half-integral extreme points. A single low/high signed direction
    cancels all tight pairs, avoiding a graph component premise. -/
theorem private_price_extreme_half_integral
    (adj : E → E → Prop) (hNoLoop : ∀ e, ¬adj e e)
    (unit : Finset E) (u : E → ℝ) (hu : u∈(privatePriceFeasible adj unit).extremePoints ℝ) :
    ∀ e, u e=0 ∨ u e=1/2 ∨ u e=1 := by
  classical
  let R := E ⊕ {p : E×E // adj p.1 p.2}
  let row : R → Finset E
    | .inl e => {e}
    | .inr p => {p.val.1,p.val.2}
  have hPair (p : {p : E×E // adj p.1 p.2}) (z : E → ℝ) :
      rankLoad z (row (.inr p))=z p.val.1+z p.val.2 := by
    have hne : p.val.1≠p.val.2 := fun h => hNoLoop _ (h ▸ p.property)
    simp [row,rankLoad,hne]
  have hBounds (z : E → ℝ) : RankFeasible row (fun _ => 1) z ↔
      (∀ e,0≤z e ∧ z e≤1) ∧ (∀ e f,adj e f → z e+z f≤1) := by
    constructor
    · intro h
      refine ⟨fun e => ⟨h.1 e,by simpa [row,rankLoad] using h.2 (.inl e)⟩,?_⟩
      intro e f hEF
      have hh := h.2 (.inr ⟨(e,f),hEF⟩)
      rwa [hPair] at hh
    · intro h
      refine ⟨fun e => (h.1 e).1,?_⟩
      intro i
      cases i with
      | inl e => simpa [row,rankLoad] using (h.1 e).2
      | inr p =>
        rw [hPair]
        exact h.2 _ _ p.property
  have hFeas := hBounds u |>.mpr ⟨hu.1.1,hu.1.2.2⟩
  have hStrong (y z : E → ℝ) (hy : RankFeasible row (fun _ => 1) y)
      (hz : RankFeasible row (fun _ => 1) z) (hm : ∀ e,u e=(y e+z e)/2) :
      y=u ∧ z=u := by
    obtain ⟨hyb,hyP⟩ := (hBounds y).mp hy
    obtain ⟨hzb,hzP⟩ := (hBounds z).mp hz
    have hOne (e : E) (he : e∈unit) : y e=1 ∧ z e=1 := by
      have hU := hu.1.2.1 e he
      constructor <;> linarith only [hU,hm e,(hyb e).2,(hzb e).2]
    apply hu.2 ⟨hyb,fun e he => (hOne e he).1,hyP⟩ ⟨hzb,fun e he => (hOne e he).2,hzP⟩
    refine ⟨(1/2:ℝ),(1/2:ℝ),by norm_num,by norm_num,by norm_num,?_⟩
    funext e
    change (1/2:ℝ)*y e+(1/2:ℝ)*z e=u e
    linarith only [hm e]
  let sign (a : ℝ) := if 0<a ∧ a<1/2 then (1:ℝ) else if 1/2<a ∧ a<1 then -1 else 0
  have hSig (a : ℝ) (ha0 : 0≤a) (ha1 : a≤1) : sign a+sign (1-a)=0 := by
    by_cases h0 : a=0
    · simp [h0,sign]; norm_num
    by_cases h1 : a=1
    · simp [h1,sign]; norm_num
    by_cases hh : a=1/2
    · have he : 1-a=1/2 := by linarith
      rw [he,hh]
      simp [sign]
    by_cases hb : a<1/2
    · have ha : 0<a := lt_of_le_of_ne ha0 (Ne.symm h0)
      have ht : 1/2<1-a ∧ 1-a<1 := by constructor <;> linarith
      have hnot : ¬(0<1-a ∧ 1-a<1/2) := fun h => not_lt_of_gt ht.1 h.2
      unfold sign
      rw [if_pos ⟨ha,hb⟩,if_neg hnot,if_pos ht]
      norm_num
    · have ha : 1/2<a := lt_of_le_of_ne (le_of_not_gt hb) (Ne.symm hh)
      have ha1' : a<1 := lt_of_le_of_ne ha1 h1
      have ht : 0<1-a ∧ 1-a<1/2 := by constructor <;> linarith
      unfold sign
      rw [if_neg (fun h => hb h.2),if_pos ⟨ha,ha1'⟩,if_pos ht]
      norm_num
  let v (e : E) := sign (u e)
  have hSupp (e : E) (he : v e≠0) : 0<u e := by
    rcases (hu.1.1 e).1.lt_or_eq with h|h
    · exact h
    · have hh : v e=0 := by simp [v,sign,← h]
      exact False.elim (he hh)
  have hK (i : R) (hi : rankLoad u (row i)=1) : rankLoad v (row i)=0 := by
    cases i with
    | inl e =>
      have hh : u e=1 := by simpa [row,rankLoad] using hi
      simp [row,rankLoad,v,sign,hh]; norm_num
    | inr p =>
      rw [hPair] at hi
      rw [hPair]
      have h := hSig (u p.val.1) (hu.1.1 _).1 (hu.1.1 _).2
      have h2 : u p.val.2=1-u p.val.1 := by linarith
      change sign (u p.val.1)+sign (u p.val.2)=0
      rwa [h2]
  have hZero := active_rank_rows_zero_kernel row (fun _ => 1) u hFeas hStrong v hSupp hK
  intro e
  have hz := congrFun hZero e
  change sign (u e)=0 at hz
  by_cases h0 : u e=0
  · exact Or.inl h0
  by_cases h1 : u e=1
  · exact Or.inr (Or.inr h1)
  by_cases hh : u e=1/2
  · exact Or.inr (Or.inl hh)
  have hpos : 0<u e := lt_of_le_of_ne (hu.1.1 e).1 (Ne.symm h0)
  have hlt : u e<1 := lt_of_le_of_ne (hu.1.1 e).2 h1
  by_cases hl : u e<1/2
  · unfold sign at hz
    rw [if_pos ⟨hpos,hl⟩] at hz
    norm_num at hz
  · have hHi : 1/2<u e := lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm hh)
    unfold sign at hz
    rw [if_neg (fun h => hl h.2),if_pos ⟨hHi,hlt⟩] at hz
    norm_num at hz

#print axioms private_price_extreme_half_integral
end
end MatroidBounds
