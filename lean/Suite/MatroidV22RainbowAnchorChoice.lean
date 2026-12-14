import Suite.MatroidV22SparseMixedDirectRank

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C : Type} [Fintype E] [Fintype C] [DecidableEq E] [DecidableEq C] [Nonempty C]

/-- Select a genuine ordinary anchor at every large pivot. The losses
from replacing the first clipping by the second are paid only once:
each client has a single anchor and a single group. Zero mass after
the second clipping does not invalidate the selected anchor. -/
theorem sparse_rainbow_choose_minimum_actual_anchors
    (S G : Finset E) (hGS : G⊆S)
    (A : E→Finset E) (hDis : Set.PairwiseDisjoint (↑G : Set E) A)
    (anchor : E→C) (ord : E→C→Prop)
    (x w z : E→ℝ) (hw : ∀ e,0≤w e ∧ w e≤x e) (hz : ∀ e,0≤z e ∧ z e≤x e)
    (H k loss : ℝ) (hLarge : ∀ g∈G,k-4*H≤rankLoad w (A g)) (hK : 0<k-4*H)
    (hAnchor : ∀ g∈S,∀ a∈A g,ord g (anchor a))
    (hCap : ∀ g∈S,∀ c,ord g c →
      x g+rankLoad x ((A g).filter (fun e => anchor e=c))≤1)
    (hLoss : rankLoad (fun e => x e-z e) Finset.univ≤loss) :
    let fiber (g : E) (c : C) := (A g).filter (fun e => anchor e=c)
    let D := ∑ g∈S,∑ c∈Finset.univ.filter (ord g),(1-x g-rankLoad w (fiber g c))
    ∃ j : E→C,(∀ g∈G,ord g (j g) ∧ (fiber g (j g)).Nonempty) ∧
      (∑ g∈G,(1-x g-rankLoad z (fiber g (j g))))≤(D+loss)/(k-4*H) := by
  classical
  dsimp only
  let F (g : E) (c : C) := (A g).filter (fun e => anchor e=c)
  let O (g : E) := (Finset.univ : Finset C).filter (ord g)
  let avail (g : E) := (Finset.univ : Finset C).filter (fun c => 0<rankLoad w (F g c))
  let δ (v : E→ℝ) (g : E) (c : C) := 1-x g-rankLoad v (F g c)
  let D := ∑ g∈S,∑ c∈O g,δ w g c
  let Δ (e : E) := x e-z e
  have hΔ (e : E) : 0≤Δ e := sub_nonneg.mpr (hz e).2
  have hδ (v : E→ℝ) (hv : ∀ e,v e≤x e) (g : E) (hg : g∈S) (c : C) (hc : c∈O g) :
      0≤δ v g c := by
    have hh := hCap g hg c (Finset.mem_filter.mp hc).2
    have h := Finset.sum_le_sum (s := F g c) (fun e _ => hv e)
    change rankLoad v (F g c)≤rankLoad x (F g c) at h
    dsimp [δ]
    linarith only [hh,h]
  have hAO (g : E) (hg : g∈S) : avail g⊆O g := by
    intro c hc
    have hp := (Finset.mem_filter.mp hc).2
    have hN : (F g c).Nonempty := by
      apply Classical.byContradiction
      intro hn
      simp [rankLoad,Finset.not_nonempty_iff_eq_empty.mp hn] at hp
    obtain ⟨a,ha⟩ := hN
    have hh := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.2 ▸ hAnchor g hg a hh.1⟩
  have hCount (g : E) (hg : g∈G) : k-4*H≤((avail g).card:ℝ) := by
    have hf : rankLoad w (A g)=∑ c : C,rankLoad w (F g c) :=
      (sparse_direct_volume_partition anchor w (A g)).symm
    have hLarge' := (hLarge g hg).trans_eq hf
    have hEq : (∑ c∈avail g,rankLoad w (F g c))=∑ c : C,rankLoad w (F g c) :=
      Finset.sum_subset (Finset.subset_univ _) (fun c _ hc => le_antisymm
        (le_of_not_gt (fun hp => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)))
        (Finset.sum_nonneg (fun e _ => (hw e).1)))
    calc
      _ ≤ ∑ c∈avail g,rankLoad w (F g c) := hLarge'.trans_eq hEq.symm
      _ ≤ ∑ _∈avail g,(1:ℝ) := Finset.sum_le_sum (fun c hc => by
        have hd := hδ w (fun e => (hw e).2) g (hGS hg) c ((hAO g (hGS hg)) hc)
        have hx := (hw g).1.trans (hw g).2
        dsimp [δ] at hd
        linarith only [hd,hx])
      _ = _ := by simp
  have hChoose (g : E) (hg : g∈G) : ∃ c∈avail g,∀ c'∈avail g,δ z g c≤δ z g c' := by
    have hpos : (0:ℝ)<((avail g).card:ℝ) := hK.trans_le (hCount g hg)
    have hN : (avail g).Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
    exact Finset.exists_min_image (avail g) (δ z g) hN
  choose pick hpick hmin using hChoose
  let j (g : E) : C := if hg : g∈G then pick g hg else Classical.choice inferInstance
  have hj (g : E) (hg : g∈G) : j g∈avail g := by simpa [j,hg] using hpick g hg
  have hj' (g : E) (hg : g∈G) : ∀ c∈avail g,δ z g (j g)≤δ z g c := by
    simpa [j,hg] using hmin g hg
  have hN (g : E) (hg : g∈G) : 0≤δ z g (j g) :=
    hδ z (fun e => (hz e).2) g (hGS hg) (j g) (hAO g (hGS hg) (hj g hg))
  have hPer (g : E) (hg : g∈G) :
      (k-4*H)*δ z g (j g)≤∑ c∈O g,δ z g c := by
    calc
      _ ≤ ((avail g).card:ℝ)*δ z g (j g) := mul_le_mul_of_nonneg_right (hCount g hg) (hN g hg)
      _ = ∑ _∈avail g,δ z g (j g) := by simp [nsmul_eq_mul]
      _ ≤ ∑ c∈avail g,δ z g c := Finset.sum_le_sum (hj' g hg)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (hAO g (hGS hg))
        (fun c hc _ => hδ z (fun e => (hz e).2) g (hGS hg) c hc)
  have hD (g : E) (c : C) : δ z g c≤δ w g c+rankLoad Δ (F g c) := by
    have hw' := Finset.sum_le_sum (s := F g c) (fun e _ => (hw e).2)
    have hEq : rankLoad Δ (F g c)=rankLoad x (F g c)-rankLoad z (F g c) :=
      Finset.sum_sub_distrib
    unfold δ
    rw [hEq]
    change rankLoad w (F g c)≤rankLoad x (F g c) at hw'
    linarith only [hw']
  have hClipSum : (∑ g∈G,∑ c∈O g,rankLoad Δ (F g c))≤loss := by
    have hAll (g : E) (hg : g∈G) : (∑ c∈O g,rankLoad Δ (F g c))≤rankLoad Δ (A g) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ =>
        Finset.sum_nonneg (fun e _ => hΔ e))).trans_eq ?_
      exact sparse_direct_volume_partition anchor Δ (A g)
    have hMain := Finset.sum_le_sum hAll
    unfold rankLoad at hMain
    rw [← Finset.sum_biUnion hDis] at hMain
    exact hMain.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hΔ a)).trans hLoss)
  have hMain : (∑ g∈G,∑ c∈O g,δ z g c)≤D+loss := by
    have H := Finset.sum_le_sum (s := G) (fun g _ => Finset.sum_le_sum (s := O g) (fun c _ => hD g c))
    simp only [Finset.sum_add_distrib] at H
    apply H.trans
    exact add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg hGS (fun g hg _ =>
        Finset.sum_nonneg (fun c hc => hδ w (fun e => (hw e).2) g hg c hc))) hClipSum
  refine ⟨j,?_,?_⟩
  · intro g hg
    have ho := (Finset.mem_filter.mp (hAO g (hGS hg) (hj g hg))).2
    have hp := (Finset.mem_filter.mp (hj g hg)).2
    refine ⟨ho,?_⟩
    apply Classical.byContradiction
    intro hn
    change ¬(F g (j g)).Nonempty at hn
    simp [rankLoad,Finset.not_nonempty_iff_eq_empty.mp hn] at hp
  · change (∑ g∈G,δ z g (j g))≤(D+loss)/(k-4*H)
    apply (le_div_iff₀ hK).mpr
    rw [mul_comm,Finset.mul_sum]
    exact (Finset.sum_le_sum hPer).trans hMain

#print axioms sparse_rainbow_choose_minimum_actual_anchors
end
end MatroidBounds
