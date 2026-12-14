import Suite.MatroidV22SparseActualRows

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

def sparseLiteralClosure (r : C→Finset E→ℕ) (P : Finset E) : Finset E :=
  (Finset.univ : Finset C).biUnion (fun c => actualRankClosure (r c) P)

def sparseLiteralOverlap (r : C→Finset E→ℕ) (P : Finset E) (x : E→ℝ) : ℝ :=
  ∑ a∈sparseLiteralClosure r P,(((sparseBlockedColors r P a).card-1:ℕ):ℝ)*x a

/-- The first deterministic inequality in Exact Sparse Eq. (6), using
actual ordinary row incidences and actual original closure overlap. -/
theorem sparse_literal_expensive_private_charge
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0) (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (P T : Finset E) (hP : ∀ c,r c P=P.card) (x z q : E→ℝ)
    (hx : ∀ e,0≤x e) (hz : ∀ e,0≤z e ∧ z e≤x e)
    (hPrivate : ∀ f∈P,∀ c a,a∈sparseOrdinaryFiber part ordinary c f →
      (sparseBlockedColors r P a).card=1 → q f<q a → a∈T) :
    rankLoad (sparsePricePressure part ordinary x (fun f a => q f<q a)) P≤
      2*sparseLiteralOverlap r P x+rankLoad z T+
        (rankLoad x (sparseLiteralClosure r P)-rankLoad z (sparseLiteralClosure r P)) := by
  classical
  let U := sparseLiteralClosure r P
  let W := P.product (Finset.univ : Finset C)
  let hit (i : E×C) (a : E) := a∈sparseOrdinaryFiber part ordinary i.2 i.1 ∧ q i.1<q a
  let deg (a : E) := (sparseBlockedColors r P a).card
  let cnt (a : E) := (W.filter (fun i => hit i a)).card
  have hBlock (a : E) (i : E×C) (hi : i∈W) (hh : hit i a) :
      i.2∈sparseBlockedColors r P a :=
    sparse_ordinary_hit_is_blocked r hr part loc hR h0 ordinary hOrd P i.2 i.1
      (Finset.mem_product.mp hi).1 a hh.1
  have hCnt (a : E) : cnt a≤deg a := by
    have hh := sparse_client_count_le_blocking_colors W hit
      (fun c a => a∈actualRankClosure (r c) P) a (fun i hi hh => (Finset.mem_filter.mp (hBlock a i hi hh)).2)
      (fun i hi j hj hI hJ hc => by
        apply sparse_ordinary_rows_unique_per_color r hr part loc hR h0 ordinary hOrd P hP i.2 i.1 j.1
          (Finset.mem_product.mp hi).1 (Finset.mem_product.mp hj).1 a hI.1
        simpa only [hc] using hJ.1)
    convert hh using 2 <;> ext i <;> simp only [sparseBlockedColors,Finset.mem_filter]
  have hU (a : E) (ha : a∉U) : cnt a=0 := by
    have hN : deg a=0 := by
      unfold deg sparseBlockedColors
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro c _
      exact fun he => ha (Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,he⟩)
    have hh := hCnt a
    omega
  have hTrans (a : E) (_ : a∈U) (hd : deg a=1) (hh : 0<cnt a) : a∈T := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hh
    have hh' := Finset.mem_filter.mp hi
    exact hPrivate i.1 (Finset.mem_product.mp hh'.1).1 i.2 a hh'.2.1 hd hh'.2.2
  have hI := sparse_client_multi_or_single_bound U deg cnt x hx T hCnt hU hTrans
  have hSum : rankLoad (sparsePricePressure part ordinary x (fun f a => q f<q a)) P=
      ∑ a : E,(cnt a:ℝ)*x a := by
    have hRew (i : E×C) :
        Finset.univ.filter (hit i)=(sparseOrdinaryFiber part ordinary i.2 i.1).filter (fun a => q i.1<q a) := by
      ext a
      simp [hit]
    have hh := sparse_real_client_incidence_sum W hit x
    calc
      _ = ∑ i∈W,rankLoad x (Finset.univ.filter (hit i)) := by
        simp only [hRew,W,rankLoad,sparsePricePressure]
        exact (Finset.sum_product P (Finset.univ : Finset C)
          (fun i => ∑ a∈(sparseOrdinaryFiber part ordinary i.2 i.1).filter (fun a => q i.1<q a),x a)).symm
      _ = _ := by
        refine (Eq.trans ?_ hh).trans (Finset.sum_congr rfl (fun a _ => ?_))
        · apply Finset.sum_congr rfl
          intro i _
          apply congrArg (rankLoad x)
          ext a
          simp only [Finset.mem_filter]
        · apply congrArg (fun n : ℕ => (n:ℝ)*x a)
          apply congrArg Finset.card
          ext i
          simp only [Finset.mem_filter]
  have hMass : rankLoad x (U∩T)≤rankLoad z T+(rankLoad x U-rankLoad z U) := by
    have hZ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.inter_subset_right : U∩T⊆T) (fun a _ _ => (hz a).1)
    have hD := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.inter_subset_left : U∩T⊆U) (fun a _ _ => sub_nonneg.mpr (hz a).2)
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib] at hD
    change rankLoad z (U∩T)≤rankLoad z T at hZ
    change rankLoad x (U∩T)-rankLoad z (U∩T)≤rankLoad x U-rankLoad z U at hD
    linarith only [hZ,hD]
  rw [hSum]
  change _≤2*(∑ a∈U,((deg a-1:ℕ):ℝ)*x a)+rankLoad z T+(rankLoad x U-rankLoad z U)
  linarith only [hI,hMass]

#print axioms sparse_literal_expensive_private_charge
end
end MatroidBounds
