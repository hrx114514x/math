import Suite.MatroidV22PrivateMonochromeSupports
import Suite.MatroidV22PrivateRankRows
import Suite.MatroidV10PrivateDirectionDegree
import Suite.MatroidV10PrivateActiveRoom
import Suite.MatroidV10PrivateLocalMove

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V C G E : Type} [Fintype V] [Fintype C] [Fintype G] [DecidableEq V] [DecidableEq C] [DecidableEq G]

/-- A genuine boundary move for the rank polytope. Active groups are chosen
from the present fractional variables rather than supplied externally. -/
theorem private_actual_rank_boundary_move
    (r : Finset V → ℕ) (h0 : r ∅=0) (hc : ∀ S,r S≤S.card)
    (hm : ∀ ⦃A B⦄,A⊆B → r A≤r B)
    (hs : ∀ A B,r (A∪B)+r (A∩B)≤r A+r B)
    (rc : C → Finset V → ℕ) (color : V → C)
    (hSplit : ∀ T,r T=∑ c,rc c (T.filter (fun e => color e=c)))
    (hLocal : ∀ y, (∀ i,privateRankRow i y≤privateRankBound r i) →
      ∀ c (T : Finset V),rankLoad y (T.filter (fun e => color e=c)) ≤ rc c (T.filter (fun e => color e=c)))
    (A : G → Finset E) (vars : E → Finset V) (w : E → ℝ)
    (gvars : G → Finset V) (owner : V → Option G)
    (hOwn : ∀ g v,v∈gvars g ↔ owner v=some g)
    (hGroup : ∀ g a,a∈A g → vars a⊆gvars g)
    (hw : ∀ g a,a∈A g → 0≤w a)
    (hColor : ∀ g a,a∈A g → Set.InjOn color (↑(vars a) : Set V))
    (m : V → V → ℝ) (mSym : ∀ v u,m v u=m u v)
    (mDom : ∀ u v,u≠v → ∀ g,
      rankLoad w ((A g).filter (fun a => u∈vars a ∧ v∈vars a))≤m u v)
    (ε K : ℝ) (hε : 0<ε) (hK : 0≤K)
    (hSquares : ∀ v,(∑ u : V,(m v u)^2)≤K)
    (R : ℕ) (hR : 12*(1+⌊2*K/ε^2⌋₊)≤R)
    (y : V → ℝ) (hy : ∀ i,privateRankRow i y≤privateRankBound r i)
    (hFrac : ¬∀ v,y v=0 ∨ y v=1) :
    ∃ Y : V → ℝ,
      (∀ i,privateRankRow i Y≤privateRankBound r i) ∧
      ((Finset.univ : Finset (Finset V ⊕ V)).filter (fun i => privateRankRow i y=privateRankBound r i)) ⊂
        ((Finset.univ : Finset (Finset V ⊕ V)).filter (fun i => privateRankRow i Y=privateRankBound r i)) ∧
      (∀ v,(y v=0 ∨ y v=1) → Y v=y v) ∧
      ∀ g, R<((gvars g).filter (fun v => ¬(y v=0 ∨ y v=1))).card →
        privateGroupPotential (A g) vars w (gvars g) ε y (fun _ => 0) 0≤
        privateGroupPotential (A g) vars w (gvars g) ε Y (fun _ => 0) 0 := by
  classical
  let live := (Finset.univ : Finset V).filter (fun v => 0<y v ∧ y v<1)
  let liveGroup (g : G) := (gvars g).filter (fun v => 0<y v ∧ y v<1)
  let active := (Finset.univ : Finset G).filter (fun g => R<(liveGroup g).card)
  have hBox := private_rank_rows_box r hc y hy
  have hNot (v : V) : ¬(y v=0 ∨ y v=1) ↔ 0<y v ∧ y v<1 := by
    push_neg
    exact ⟨fun h => ⟨lt_of_le_of_ne (hBox v).1 h.1.symm,lt_of_le_of_ne (hBox v).2 h.2⟩,
      fun h => ⟨h.1.ne',h.2.ne⟩⟩
  have hLive : live.Nonempty := by
    by_contra! h
    apply hFrac
    intro v
    by_contra! hv
    apply h
    refine ⟨v,?_⟩
    change v∈(Finset.univ : Finset V).filter (fun v => 0<y v ∧ y v<1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hNot v).mp (by tauto)⟩
  have hDisGrp : Set.PairwiseDisjoint (↑active : Set G) liveGroup := by
    intro g _ a _ hne
    change Disjoint (liveGroup g) (liveGroup a)
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact hne (Option.some.inj (((hOwn g v).mp (Finset.mem_filter.mp hv).1).symm.trans
      ((hOwn a v).mp (Finset.mem_filter.mp hv').1)))
  obtain ⟨U,hU,hSupply,hInfo⟩ := private_monochrome_tangent_support_density r h0 hm hs y hBox
    ((private_rank_rows_feasible r y).mp hy).2 rc color hSplit (hLocal y hy)
  let neigh (d : Finset V) := U.filter (fun e => e≠d ∧ ∃ v∈d,∃ u∈e, ε<m v u)
  let deg := ⌊2*K/ε^2⌋₊
  have hDeg (d : Finset V) (hd : d∈U) : (neigh d).card≤deg := by
    apply (Nat.le_floor_iff (show 0≤2*K/ε^2 by positivity)).mpr
    exact private_direction_conflict_degree U id
      (fun e he => by change e.card≤2; rcases (hInfo e he).1 with h|h <;> omega) hU m ε K hε hK hSquares d hd
  have hSymU (d e : Finset V) (hd : d∈U) (he : e∈U) : d∈neigh e ↔ e∈neigh d := by
    constructor <;> intro h
    · obtain ⟨_,hne,v,hve,u,hud,hm⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨he,hne.symm,u,hud,v,hve,by rwa [mSym]⟩
    · obtain ⟨_,hne,v,hvd,u,hue,hm⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hd,hne.symm,u,hue,v,hvd,by rwa [mSym]⟩
  let adj (d : Finset V) := if d∈U then neigh d else ∅
  have hSym (d e : Finset V) : d∈adj e ↔ e∈adj d := by
    by_cases hd : d∈U <;> by_cases he : e∈U
    · simpa [adj,hd,he] using hSymU d e hd he
    · simp [adj,he,hd,neigh]
    · simp [adj,he,hd,neigh]
    · simp [adj,he,hd,neigh]
  obtain ⟨D,hD,hInd,hDim⟩ := private_active_group_room live hLive active liveGroup hDisGrp
    (fun g _ v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩)
    R (fun g hg => (Finset.mem_filter.mp hg).2) U adj deg hSym
    (fun d hd => by simpa [adj,hd] using hDeg d hd) hSupply hR
  let T := {d : Finset V // d∈D}
  let H := {g : G // g∈active}
  let S (d : T) := d.val
  have hDir (d : T) := private_construct_tangent_direction r y d.val
    (hInfo _ (hD d.property)).1 (hInfo _ (hD d.property)).2.1 (hInfo _ (hD d.property)).2.2.1
  choose dir hDir hTang using hDir
  let owner' (v : V) : Option H :=
    match owner v with
    | none => none
    | some g => if hg : g∈active then some ⟨g,hg⟩ else none
  have hOwn' (g : H) (v : V) : v∈gvars g.val ↔ owner' v=some g := by
    rw [hOwn]
    cases h : owner v with
    | none => simp [owner',h]
    | some a =>
      by_cases ha : a=g.val
      · subst a; simp [owner',h,g.property]
      · by_cases hb : a∈active
        · have hh : (⟨a,hb⟩ : H)≠g := fun eq => ha (congrArg Subtype.val eq)
          simp [owner',h,hb,ha,hh]
        · simp [owner',h,hb,ha]
  have hDisT : Set.PairwiseDisjoint (Set.univ : Set T) S := by
    intro d _ e _ hde
    exact hU (hD d.property) (hD e.property) (fun h => hde (Subtype.ext h))
  have hSmall (d e : T) (hde : d≠e) (u : V) (hu : u∈S d) (v : V) (hv : v∈S e) (g : H) :
      rankLoad w ((A g.val).filter (fun a => u∈vars a ∧ v∈vars a))≤ε := by
    have hNe : d.val≠e.val := fun h => hde (Subtype.ext h)
    have hxy : u≠v := by
      intro huv
      exact (Finset.disjoint_left.mp (hDisT (Set.mem_univ d) (Set.mem_univ e) hde)) hu (huv ▸ hv)
    apply (mDom u v hxy g.val).trans
    apply le_of_not_gt
    intro h
    apply hInd e.val e.property d.val d.property hNe.symm
    simp only [adj,dif_pos,if_pos (hD d.property),neigh,Finset.mem_filter]
    exact ⟨hD e.property,hNe.symm, u,hu,v,hv,h⟩
  obtain ⟨Y,hY,hYT,hFixed,hMon⟩ := private_local_boundary_move_from_directions
    privateRankRow (privateRankBound r) y hy (private_rank_rows_box r hc) private_rank_rows_bounded
    (fun g : H => A g.val) vars w (fun g : H => gvars g.val) owner' hOwn'
    (fun g => hGroup g.val) (fun g => hw g.val) color (fun g => hColor g.val) ε hε
    S (fun d => by
      change d.val.Nonempty ∧ d.val.card≤2
      have hh := (hInfo _ (hD d.property)).1
      exact ⟨Finset.card_pos.mp (by rcases hh with h|h <;> omega),by rcases hh with h|h <;> omega⟩)
    hDisT dir hDir (fun d => (hInfo _ (hD d.property)).2.1) hTang
    (fun d u v hu hv => (hInfo _ (hD d.property)).2.2.2 u hu v hv) hSmall (by simpa [H,T] using hDim)
  refine ⟨Y,hY,hYT,hFixed,fun g hg => ?_⟩
  have he : (gvars g).filter (fun v => ¬(y v=0 ∨ y v=1))=liveGroup g := by
    ext v
    exact ⟨fun hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,(hNot v).mp (Finset.mem_filter.mp hv).2⟩,
      fun hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,(hNot v).mpr (Finset.mem_filter.mp hv).2⟩⟩
  rw [he] at hg
  exact hMon ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩⟩

#print axioms private_actual_rank_boundary_move
end
end MatroidBounds
