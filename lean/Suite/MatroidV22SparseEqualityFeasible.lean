import Suite.MatroidV22SparseEqualityConverse

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C V J : Type} [Fintype E] [Fintype C] [DecidableEq E] [DecidableEq C]
  [DecidableEq V] [DecidableEq J]

/-- Uniform line weight on a disjoint union of genuine truncated planes
saturates each slot, and therefore is feasible in the original ranks. -/
theorem sparse_exact_uniform_plane_rank_feasible
    (r : C→Finset E→ℕ) (s : C→E→V) (col : V→C)
    (hCol : ∀ c a,col (s c a)=c) (hR : ∀ c T,r c T=(T.image (s c)).card)
    (G : Finset J) (A : J→Finset E) (d : ℕ) (hd : 0<d) (hC : 2≤Fintype.card C)
    (x : E→ℝ) (hx : ∀ e,0≤x e)
    (hCover : Finset.univ=G.biUnion A)
    (hDis : Set.PairwiseDisjoint (↑G : Set J) A) :
    let ed (a : E) := (Finset.univ : Finset C).image (fun c => s c a)
    let P (j : J) := (A j).biUnion ed
    let L (j : J) := (A j).image ed
    Set.PairwiseDisjoint (↑G : Set J) P →
    (∀ j∈G,∀ c,((P j).filter (fun v => col v=c)).card=d) →
    (∀ j∈G,∀ v∈P j,∀ w∈P j,col v≠col w → ∃! l,l∈L j ∧ v∈l ∧ w∈l) →
    (∀ j∈G,∀ l∈L j,rankLoad x ((A j).filter (fun e => ed e=l))=1/(d:ℝ)) →
    x∈commonRankSet r := by
  classical
  dsimp only
  intro hDP hPt hPair hMass
  let ed (a : E) := (Finset.univ : Finset C).image (fun c => s c a)
  let P (j : J) := (A j).biUnion ed
  let L (j : J) := (A j).image ed
  have hin (c : C) (a : E) : s c a∈ed a := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have huniq (a : E) (c : C) (v : V) (hv : v∈ed a) (hc : col v=c) : v=s c a := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    rw [hCol] at hc
    subst i
    rfl
  have hDegree (g : J) (hg : g∈G) (v : V) (hv : v∈P g) :
      ((L g).filter (fun l => v∈l)).card=d := by
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1<(Finset.univ : Finset C).card by
      rw [Finset.card_univ]; omega)
    have h₀ : ∃ c,c≠col v := by
      by_cases h : i=col v
      · exact ⟨j,fun hh => hij (h.trans hh.symm)⟩
      · exact ⟨i,h⟩
    obtain ⟨c,hc⟩ := h₀
    let U := (L g).filter (fun l => v∈l)
    let T := (P g).filter (fun w => col w=c)
    have hEx (l : Finset V) (hl : l∈U) : ∃ w,w∈l ∧ col w=c := by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hl).1
      exact ⟨s c a,hin _ _,hCol _ _⟩
    let chooseSlot (l : Finset V) (hl : l∈U) := (hEx l hl).choose
    have hSlot (l : Finset V) (hl : l∈U) : chooseSlot l hl∈T := by
      have h := (hEx l hl).choose_spec
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hl).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨a,ha,h.1⟩,h.2⟩
    have hCard : U.card=T.card := by
      apply Finset.card_bij chooseSlot hSlot
      · intro l hl m hm h
        have hW := Finset.mem_filter.mp (hSlot l hl)
        obtain ⟨a,ha,hu⟩ := hPair g hg v hv _ hW.1 (by rw [hW.2]; exact hc.symm)
        exact (hu l ⟨(Finset.mem_filter.mp hl).1,(Finset.mem_filter.mp hl).2,(hEx l hl).choose_spec.1⟩).trans
          (hu m ⟨(Finset.mem_filter.mp hm).1,(Finset.mem_filter.mp hm).2,
            h ▸ (hEx m hm).choose_spec.1⟩).symm
      · intro w hw
        have hW := Finset.mem_filter.mp hw
        obtain ⟨l,hl,_⟩ := hPair g hg v hv w hW.1 (by rw [hW.2]; exact hc.symm)
        have hU : l∈U := Finset.mem_filter.mpr ⟨hl.1,hl.2.1⟩
        refine ⟨l,hU,?_⟩
        obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hl.1
        change ed a=l at he
        have hx' := (hEx l hU).choose_spec
        exact (huniq a c _ (by rw [he]; exact hx'.1) hx'.2).trans
          (huniq a c w (by rw [he]; exact hl.2.2) hW.2).symm
    exact hCard.trans (hPt g hg c)
  have hGroupSlot (g : J) (hg : g∈G) (c : C) (v : V) (hv : v∈P g) (hcv : col v=c) :
      rankLoad x ((A g).filter (fun e => s c e=v))=1 := by
    let S := (A g).filter (fun e => s c e=v)
    let T := (L g).filter (fun l => v∈l)
    have hMaps (e : E) (he : e∈S) : ed e∈T := by
      obtain ⟨he,he'⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he,he' ▸ hin c e⟩
    change rankLoad x S=1
    rw [show rankLoad x S=∑ l∈T,rankLoad x (S.filter (fun e => ed e=l)) from
      (Finset.sum_fiberwise_of_maps_to hMaps x).symm]
    have hEq (l : Finset V) (hl : l∈T) :
        S.filter (fun e => ed e=l)=(A g).filter (fun e => ed e=l) := by
      ext a
      simp only [S,Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(huniq a c v (h.2.symm ▸ (Finset.mem_filter.mp hl).2) hcv).symm⟩,h.2⟩⟩
    rw [Finset.sum_congr rfl (fun l hl => by rw [hEq l hl,hMass g hg l (Finset.mem_filter.mp hl).1])]
    simp only [Finset.sum_const,nsmul_eq_mul]
    rw [show T.card=d from hDegree g hg v hv]
    have hd0 : (0:ℝ)<d := by exact_mod_cast hd
    field_simp
  have hCap (c : C) (v : V) : rankLoad x ((Finset.univ : Finset E).filter (fun e => s c e=v))≤1 := by
    let S := (Finset.univ : Finset E).filter (fun e => s c e=v)
    by_cases h : S.Nonempty
    · obtain ⟨a,ha⟩ := h
      obtain ⟨g,hg,hga⟩ := Finset.mem_biUnion.mp (hCover ▸ (Finset.mem_univ a))
      have he := (Finset.mem_filter.mp ha).2
      have hv : v∈P g := Finset.mem_biUnion.mpr ⟨a,hga,he ▸ hin c a⟩
      have hEq : S=(A g).filter (fun e => s c e=v) := by
        ext b
        constructor
        · intro hb
          obtain ⟨j,hj,hjb⟩ := Finset.mem_biUnion.mp (hCover ▸ (Finset.mem_univ b))
          have hb' := (Finset.mem_filter.mp hb).2
          have hw : v∈P j := Finset.mem_biUnion.mpr ⟨b,hjb,hb' ▸ hin c b⟩
          have hjg : j=g := by
            apply Classical.byContradiction
            intro hn
            exact Finset.disjoint_left.mp (hDP hj hg hn) hw hv
          exact Finset.mem_filter.mpr ⟨hjg ▸ hjb,hb'⟩
        · intro hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hb).2⟩
      change rankLoad x S≤1
      rw [hEq,hGroupSlot g hg c v hv (he ▸ hCol c a)]
    · change rankLoad x S≤1
      rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp [rankLoad]
  refine ⟨hx,?_⟩
  intro c S
  rw [hR]
  rw [show rankLoad x S=∑ v∈S.image (s c),rankLoad x (S.filter (fun e => s c e=v)) from
    (Finset.sum_fiberwise_of_maps_to (fun e he => Finset.mem_image_of_mem _ he) x).symm]
  calc
    _ ≤ ∑ _∈S.image (s c),(1:ℝ) := Finset.sum_le_sum (fun v _ =>
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.subset_univ _))
        (fun a _ _ => hx a)).trans (hCap c v))
    _ = _ := by simp

#print axioms sparse_exact_uniform_plane_rank_feasible
end
end MatroidBounds
