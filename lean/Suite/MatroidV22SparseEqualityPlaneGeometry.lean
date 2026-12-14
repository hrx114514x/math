import Suite.MatroidV22SparseEqualityGroups
import Suite.MatroidV10PrivatePlaneGroupLoads
import Suite.MatroidV10SparseMergedCap

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C]
  [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- At mass d, the actual merged line family has full truncated-plane
geometry, saturated slots, and unit/d mass on every line. -/
theorem sparse_literal_exact_plane_geometry
    (A : Finset E) (ed : E→Finset V) (col : V→C) (d : ℕ) (hd : 2≤d)
    (hC : Fintype.card C=d+1)
    (hSize : ∀ a∈A,(ed a).card=d+1)
    (hColor : ∀ a∈A,∀ c,∃! v,v∈ed a ∧ col v=c)
    (hMeet : ∀ a∈A,∀ b∈A,∃ v,v∈ed a ∧ v∈ed b)
    (x : E→ℝ) (hx : ∀ a,0≤x a)
    (hCap : ∀ v,rankLoad x (A.filter (fun a => v∈ed a))≤1)
    (hMass : rankLoad x A=d) :
    let L := A.image ed
    let U := A.biUnion ed
    L.card=d*d ∧
      (∀ l∈L,∀ m∈L,l≠m → (l∩m).card=1) ∧
      (∀ c,(U.filter (fun v => col v=c)).card=d) ∧
      (∀ v∈U,∀ w∈U,col v≠col w → ∃! l,l∈L ∧ v∈l ∧ w∈l) ∧
      (∀ v∈U,rankLoad x (A.filter (fun a => v∈ed a))=1) ∧
      ∀ l∈L,rankLoad x (A.filter (fun a => ed a=l))=1/(d:ℝ) := by
  classical
  dsimp only
  let F := {e // e∈A}
  letI : Fintype F := Fintype.ofFinset A (fun _ => Iff.rfl)
  let edge (e : F) := ed e.val
  let w (e : F) := x e.val
  have hFT : (∑ e : F,w e)=d := by
    rw [← Finset.attach_eq_univ (s := A)]
    change (∑ e ∈ A.attach,x e.val)=_
    rw [Finset.sum_attach]
    exact hMass
  have hRow (v : V) : rankLoad w (FKS.vertexRow edge v)=rankLoad x (A.filter (fun a => v∈ed a)) := by
    have hh : FKS.vertexRow edge v=(A.filter (fun a => v∈ed a)).subtype (fun e => e∈A) := by
      ext a
      rw [@Finset.mem_subtype E (fun e => e∈A) _ (A.filter (fun a => v∈ed a)) a]
      simp [FKS.vertexRow,edge,a.property]
    rw [hh]
    unfold rankLoad
    change (∑ a∈(A.filter (fun e => v∈ed e)).subtype (fun e => e∈A),x a.val)=_
    rw [Finset.sum_subtype_eq_sum_filter x,Finset.filter_eq_self.mpr (fun e he => (Finset.mem_filter.mp he).1)]
  have hWX : w∈FKS.fracSet edge := by
    refine ⟨fun a => hx a.val,?_⟩
    intro v
    change rankLoad w (FKS.vertexRow edge v)≤1
    rw [hRow]
    exact hCap v
  have hn : (d:ℝ)-1/(2*(d:ℝ)-1)<∑ a : F,w a := by
    have hd' : (2:ℝ)≤d := by exact_mod_cast hd
    rw [hFT]
    exact sub_lt_self _ (one_div_pos.mpr (show (0:ℝ)<2*(d:ℝ)-1 by linarith only [hd']))
  obtain ⟨z,hz,hTotal,hSupp,hUnif,hLin,hAll,hPts,hPair⟩ :=
    near_extremal_partite_family_is_exact_plane edge col d hd hC
      (fun e => hSize e.val e.property) (fun e => hColor e.val e.property)
      (fun e f => hMeet e.val e.property f.val f.property) w hWX hn
  let L := A.image ed
  let U := A.biUnion ed
  let G := {e : F // 0<z e}
  let Z (e : G) := edge e.val
  have hMap : (Finset.univ : Finset G).image Z=L := by
    ext l
    constructor
    · intro hl
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hl
      exact Finset.mem_image.mpr ⟨e.val.val,e.val.property,rfl⟩
    · intro hl
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨a,ha,hEd⟩ := hAll ⟨e,he⟩
      exact Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,hEd⟩
  have hInj : Function.Injective Z := by
    intro e f h
    apply Subtype.ext
    apply Classical.byContradiction
    intro hne
    have hh := hLin e.val f.val e.property f.property hne
    change edge e.val=edge f.val at h
    rw [← h,Finset.inter_self,hSize e.val.val e.val.property] at hh
    omega
  have hLC : L.card=d*d := by
    rw [← hMap,Finset.card_image_of_injective _ hInj,Finset.card_univ]
    exact hSupp
  have hRep (l : Finset V) (hl : l∈L) : ∃ e : G,Z e=l := by
    rw [← hMap] at hl
    obtain ⟨e,_,hh⟩ := Finset.mem_image.mp hl
    exact ⟨e,hh⟩
  have hUse (v : V) : v∈U ↔ ∃ e : G,v∈Z e := by
    constructor
    · intro hv
      obtain ⟨a,ha,hv⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨e,he⟩ := hRep (ed a) (Finset.mem_image.mpr ⟨a,ha,rfl⟩)
      exact ⟨e,he.symm ▸ hv⟩
    · rintro ⟨e,he⟩
      exact Finset.mem_biUnion.mpr ⟨e.val.val,e.val.property,he⟩
  have hMrg (l : Finset V) (hl : l∈L) : rankLoad x (A.filter (fun a => ed a=l))≤1/(d:ℝ) := by
    obtain ⟨e,he⟩ := hRep l hl
    have hh := sparse_duplicate_line_cap edge w hWX (fun e f =>
      hMeet e.val e.property f.val f.property) e.val
    have he' : edge e.val=l := he
    have hMassL : rankLoad w ((Finset.univ : Finset F).filter (fun f => edge f=l))=
        rankLoad x (A.filter (fun a => ed a=l)) := by
      have hh : (Finset.univ : Finset F).filter (fun f => edge f=l)=
          (A.filter (fun a => ed a=l)).subtype (fun a => a∈A) := by
        ext a
        rw [@Finset.mem_subtype E (fun e => e∈A) _ (A.filter (fun a => ed a=l)) a]
        simp [edge,a.property]
      rw [hh,rankLoad]
      change (∑ a∈(A.filter (fun a => ed a=l)).subtype (fun a => a∈A),x a.val)=_
      rw [Finset.sum_subtype_eq_sum_filter x,Finset.filter_eq_self.mpr (fun e he => (Finset.mem_filter.mp he).1)]
      rfl
    rw [hFT,he',hMassL] at hh
    have hCard : l.card=d+1 := by
      rw [← he']
      exact hSize e.val.val e.val.property
    rw [hCard,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hh
    apply (le_div_iff₀ (by exact_mod_cast (show 0<d by omega))).mpr
    rw [mul_comm]
    linarith only [hh]
  have hMrgExact (l : Finset V) (hl : l∈L) : rankLoad x (A.filter (fun a => ed a=l))=1/(d:ℝ) := by
    apply le_antisymm (hMrg l hl)
    apply le_of_not_gt
    intro hLess
    have hStrict := Finset.sum_lt_sum (s := L)
      (f := fun l => rankLoad x (A.filter (fun a => ed a=l))) (g := fun _ => (1:ℝ)/(d:ℝ))
      hMrg ⟨l,hl,hLess⟩
    have hW := Finset.sum_fiberwise_of_maps_to (s := A) (t := L) (g := ed) (fun a ha => Finset.mem_image.mpr ⟨a,ha,rfl⟩) x
    change (∑ l∈L,rankLoad x (A.filter (fun a => ed a=l)))=rankLoad x A at hW
    rw [hW,hMass,Finset.sum_const,nsmul_eq_mul,hLC,Nat.cast_mul] at hStrict
    have hZ : (d:ℝ)*(d:ℝ)*(1/(d:ℝ))=d := by
      field_simp [show (d:ℝ)≠0 by exact_mod_cast (show d≠0 by omega)]
    exact (lt_irrefl _) (hStrict.trans_eq hZ)
  have hP (v : V) (hv : v∈U) : rankLoad x (A.filter (fun a => v∈ed a))=1 := by
    have hh := private_near_plane_group_loads ed col A d hd hC hSize hColor hMeet x hx
      (fun v => rankLoad x (A.filter (fun a => v∈ed a))) (fun _ => rfl) hCap (by
        rw [hMass,sub_self]
        positivity)
    have he := hh.2.1 v hv
    rw [hMass,sub_self,sub_zero] at he
    exact le_antisymm (hCap v) he
  refine ⟨hLC,?_,?_,?_,hP,hMrgExact⟩
  · intro l hl m hm hne
    obtain ⟨e,he⟩ := hRep l hl
    obtain ⟨f,hf⟩ := hRep m hm
    rw [← he,← hf]
    exact hLin e.val f.val e.property f.property (fun hh => hne (he.symm.trans ((congrArg edge hh).trans hf)))
  · intro c
    have hEq : (U.filter (fun v => col v=c))=usedColorPoints Z col c := by
      ext v
      simp only [Finset.mem_filter,usedColorPoints,Finset.mem_univ,true_and,hUse]
    rw [hEq]
    exact hPts c
  · intro v hv w hw hne
    obtain ⟨e,he⟩ := (hUse v).mp hv
    obtain ⟨f,hf⟩ := (hUse w).mp hw
    obtain ⟨g,hg,hUni⟩ := hPair v w ⟨e.val,e.property,he⟩ ⟨f.val,f.property,hf⟩ hne
    let a : G := ⟨g,hg.1⟩
    have ha : Z a∈L := by rw [← hMap]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine ⟨Z a,⟨ha,hg.2⟩,?_⟩
    intro m hm
    obtain ⟨f,hf⟩ := hRep m hm.1
    have hMem : v∈edge f.val ∧ w∈edge f.val := by
      change v∈Z f ∧ w∈Z f
      rw [hf]
      exact hm.2
    have he := hUni f.val ⟨f.property,hMem⟩
    exact hf.symm.trans (congrArg edge he)

#print axioms sparse_literal_exact_plane_geometry
end
end MatroidBounds
