import Suite.MatroidV22PrivateActiveMove
import Suite.MatroidV10PrivateRoundingFinish

open scoped BigOperators
namespace MatroidBounds
noncomputable section
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable
variable {V C G E : Type} [Fintype V] [Fintype C] [Fintype G] [DecidableEq V] [DecidableEq C] [DecidableEq G]

/-- Weighted degree-two overlap as in private_slots (1); the diagonal is
excluded, and variables without the same owner do not overlap. -/
def privateActualPairMass (A : G → Finset E) (vars : E → Finset V) (w : E → ℝ)
    (owner : V → Option G) (u v : V) : ℝ :=
  if u=v then 0 else match owner u with
    | none => 0
    | some g => if owner v=some g then
        rankLoad w ((A g).filter (fun a => u∈vars a ∧ v∈vars a)) else 0

theorem private_actual_pair_mass_symm
    (A : G → Finset E) (vars : E → Finset V) (w : E → ℝ) (owner : V → Option G) :
    ∀ u v,privateActualPairMass A vars w owner u v=privateActualPairMass A vars w owner v u := by
  classical
  intro u v
  by_cases h : u=v
  · subst v; rfl
  cases hu : owner u <;> cases hv : owner v
  · simp [privateActualPairMass, h, Ne.symm h, hu, hv]
  · simp [privateActualPairMass, h, Ne.symm h, hu, hv]
  · simp [privateActualPairMass, h, Ne.symm h, hu, hv]
  · rename_i g j
    by_cases hj : j=g
    · subst j; simp [privateActualPairMass,h,Ne.symm h,hu,hv,and_comm]
    · simp [privateActualPairMass,h,Ne.symm h,hu,hv,hj,Ne.symm hj]

theorem private_actual_pair_mass_dominates
    (A : G → Finset E) (vars : E → Finset V) (w : E → ℝ) (owner : V → Option G)
    (gvars : G → Finset V)
    (hOwn : ∀ g v, v∈gvars g ↔ owner v=some g)
    (hGroup : ∀ g a, a∈A g → vars a⊆gvars g)
    (hw : ∀ g a,a∈A g → 0≤w a) :
    ∀ u v,u≠v → ∀ g, rankLoad w ((A g).filter (fun a => u∈vars a ∧ v∈vars a))≤
        privateActualPairMass A vars w owner u v := by
  classical
  intro u v hne g
  have hForce (a : E) (ha : a∈(A g).filter (fun a => u∈vars a ∧ v∈vars a)) :
      owner u=some g ∧ owner v=some g := by
    obtain ⟨ha,hu,hv⟩ := Finset.mem_filter.mp ha
    exact ⟨(hOwn g u).mp (hGroup g a ha hu),(hOwn g v).mp (hGroup g a ha hv)⟩
  by_cases h : owner u=some g ∧ owner v=some g
  · simp [privateActualPairMass,hne,h.1,h.2]
  · have hEmp : (A g).filter (fun a => u∈vars a ∧ v∈vars a)=∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (fun ⟨a,ha⟩ => h (hForce a ha))
    have hPos : 0≤privateActualPairMass A vars w owner u v := by
      unfold privateActualPairMass
      rw [if_neg hne]
      cases hu : owner u
      · exact le_rfl
      · rename_i j
        by_cases hv : owner v=some j
        · simp only [hv,if_pos]
          exact Finset.sum_nonneg (fun a ha => hw j a (Finset.mem_filter.mp ha).1)
        · simp [hv]
    rw [hEmp]
    exact hPos

/-- PRIVATE SLOTS Eq. (1): actual simultaneous rounding for an
arbitrary finite direct sum of color matroids. No direction, basis
oracle, connectivity assumption, or termination condition is supplied. -/
theorem private_simultaneous_rounding_exact
    (r : Finset V → ℕ) (h0 : r ∅=0) (hc : ∀ S,r S≤S.card)
    (hm : ∀ ⦃A B⦄,A⊆B → r A≤r B)
    (hs : ∀ A B,r (A∪B)+r (A∩B)≤r A+r B)
    (rc : C → Finset V → ℕ) (color : V → C) (h0c : ∀ c,rc c ∅=0)
    (hSplit : ∀ T,r T=∑ c,rc c (T.filter (fun e => color e=c)))
    (A : G → Finset E) (vars : E → Finset V) (w : E → ℝ)
    (gvars : G → Finset V) (owner : V → Option G)
    (hOwn : ∀ g v,v∈gvars g ↔ owner v=some g)
    (hGroup : ∀ g a,a∈A g → vars a⊆gvars g)
    (hw : ∀ g a,a∈A g → 0≤w a)
    (hColor : ∀ g a,a∈A g → Set.InjOn color (↑(vars a) : Set V))
    (hLoad : ∀ g v,rankLoad w ((A g).filter (fun a => v∈vars a))≤1)
    (ε K : ℝ) (hε : 0<ε) (hK : 0≤K)
    (hSquares : ∀ v,(∑ u : V,(privateActualPairMass A vars w owner v u)^2)≤K)
    (y : V → ℝ) (hy₀ : ∀ v,0≤y v) (hy : ∀ T,rankLoad y T≤r T) :
    ∃ Y : V → ℝ, (∀ v,Y v=0 ∨ Y v=1) ∧ (∀ T,rankLoad Y T≤r T) ∧
      ∀ g, (∑ a ∈ A g,w a*(∏ v ∈ vars a,y v))-
        2*ε*(∑ v ∈ gvars g,(1-(y v)^2))-(⌈12*(1+2*K/ε^2)⌉₊:ℕ) ≤
        ∑ a ∈ A g,w a*(∏ v ∈ vars a,Y v) := by
  classical
  let R := ⌈12*(1+2*K/ε^2)⌉₊
  have hR : 12*(1+⌊2*K/ε^2⌋₊)≤R := by
    have hFloor := Nat.floor_le (show 0≤2*K/ε^2 by positivity)
    have hCeil := Nat.le_ceil (12*(1+2*K/ε^2))
    have hh : (12:ℝ)*(1+(⌊2*K/ε^2⌋₊:ℕ))≤(R:ℝ) := by
      change (12:ℝ)*(1+(⌊2*K/ε^2⌋₊:ℕ))≤(⌈12*(1+2*K/ε^2)⌉₊:ℕ)
      linarith
    exact_mod_cast hh
  let valid (Y : V → ℝ) := ∀ i,privateRankRow i Y≤privateRankBound r i
  let integral (Y : V → ℝ) := ∀ v,Y v=0 ∨ Y v=1
  let fixed (Y : V → ℝ) (v : V) := Y v=0 ∨ Y v=1
  let tight (Y : V → ℝ) := (Finset.univ : Finset (Finset V ⊕ V)).filter
    (fun i => privateRankRow i Y=privateRankBound r i)
  have hLocal (Y : V → ℝ) (hY : valid Y) (c : C) (T : Finset V) :
      rankLoad Y (T.filter (fun e => color e=c))≤rc c (T.filter (fun e => color e=c)) := by
    let U := T.filter (fun e => color e=c)
    have hR : r U = rc c U := by
      rw [hSplit,Finset.sum_eq_single c]
      · rw [show U.filter (fun e => color e=c)=U from Finset.filter_eq_self.mpr
          (fun e he => (Finset.mem_filter.mp he).2)]
      · intro b hb hbc
        rw [show U.filter (fun e => color e=b)=∅ by
          ext e
          simp only [U,Finset.mem_filter,Finset.not_mem_empty,iff_false]
          exact fun h => hbc (h.2.symm.trans h.1.2), h0c]
      · simp
    rw [← hR]
    exact ((private_rank_rows_feasible r Y).mp hY).2 _
  obtain ⟨Y,hY,hInt,hIneq⟩ := private_rounding_from_local_boundary_move A vars w gvars hGroup hw hLoad
    ε hε.le R valid integral fixed tight (private_rank_rows_box r hc)
    (fun _ h v => h v) y ((private_rank_rows_feasible r y).mpr ⟨hy₀,hy⟩) (by
      intro z hz hn
      obtain ⟨Z,hZ,hT,hFix,hMono⟩ := private_actual_rank_boundary_move r h0 hc hm hs rc color hSplit
        hLocal A vars w gvars owner hOwn hGroup hw hColor (privateActualPairMass A vars w owner)
        (private_actual_pair_mass_symm A vars w owner)
        (private_actual_pair_mass_dominates A vars w owner gvars hOwn hGroup hw)
        ε K hε hK hSquares R hR z hz hn
      exact ⟨Z,hZ,hT,fun v h => ⟨by change Z v=0 ∨ Z v=1; rw [hFix v h]; exact h,hFix v h⟩,fun g hg => by
        have hg' : R<((gvars g).filter (fun v => ¬(z v=0 ∨ z v=1))).card := by
          convert hg using 2
          ext v
          simp [fixed]
        simpa [privateGroupPotential,privateAffineProduct] using hMono g hg'⟩)
  exact ⟨Y,hInt,((private_rank_rows_feasible r Y).mp hY).2,hIneq⟩

#print axioms private_actual_pair_mass_symm
#print axioms private_actual_pair_mass_dominates
#print axioms private_simultaneous_rounding_exact
end
end MatroidBounds
