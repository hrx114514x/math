import Suite.MatroidV22SparseLiteralMultiplicity
import Suite.MatroidV22SparseCapacityLedger
import Suite.MatroidV10SparsePressureOutside

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

theorem sparse_pressure_nonnegative
    (part : C→E→B) (ordinary : C×B→Prop) (x : E→ℝ)
    (hx : ∀ e,0≤x e) (p : E→E→Prop) (e : E) :
    0≤sparsePricePressure part ordinary x p e :=
  Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun a _ => hx a))

theorem sparse_pressure_bound
    (r : C→Finset E→ℕ) (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (x : E→ℝ) (hx : ∀ e,0≤x e) (hX : ∀ c T,rankLoad x T≤r c T)
    (p : E→E→Prop) (e : E) :
    sparsePricePressure part ordinary x p e≤Fintype.card C := by
  classical
  unfold sparsePricePressure
  calc
    _ ≤ ∑ _c : C,(1:ℝ) := Finset.sum_le_sum (fun c _ =>
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a _ _ => hx a)).trans
        (sparse_ordinary_fiber_unit r part loc hR h0 ordinary hOrd x hX c e))
    _ = _ := by simp

theorem sparse_assigned_cheaper_label_hot
    (part : C→E→B) (ordinary : C×B→Prop) (x z q : E→ℝ) (hx : ∀ e,0≤x e)
    (hz : ∀ e,z e≤x e) (e : E) (A : Finset E) (p : ℝ) (hP : q e<p)
    (hA : ∀ a∈A,q a=p) (k : ℝ)
    (hContact : 3*k/5<rankLoad z (sparseOrdinaryNeighbors part ordinary e∩A)) :
    3*k/5<sparsePricePressure part ordinary x (fun e a => q e<q a) e := by
  apply hContact.trans_le
  apply (Finset.sum_le_sum (fun a _ => hz a)).trans
  apply le_trans _ (sparse_neighborhood_price_pressure_le part ordinary x hx
    (fun e a => q e<q a) e (lt_irrefl _))
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => Finset.mem_filter.mpr
    ⟨(Finset.mem_inter.mp ha).1,by change q e<q a; rw [hA a (Finset.mem_inter.mp ha).2]; exact hP⟩) (fun a _ _ => hx a)

theorem sparse_assigned_replacement_not_hot
    (r : C→Finset E→ℕ) (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (x z q : E→ℝ) (hx : ∀ e,0≤x e ∧ x e≤1) (hX : ∀ c T,rankLoad x T≤r c T)
    (hz : ∀ e,z e≤x e) (e : E) (A : Finset E) (hA : ∀ a∈A,q a=q e)
    (k : ℝ) (hk : 10^10≤k) (hK : (Fintype.card C:ℝ)=k)
    (hNear : k-9*(k/1000)≤rankLoad z (sparseOrdinaryNeighbors part ordinary e∩A)) :
    sparsePricePressure part ordinary x (fun e a => q e<q a) e≤3*k/5 := by
  classical
  let p (e a : E) := q a=q e ∧ a≠e
  let u (e a : E) := q e<q a
  let N := sparseOrdinaryNeighbors part ordinary e∩A
  have hN : rankLoad z N≤sparsePricePressure part ordinary x p e+1 := by
    have hH : rankLoad x (N.erase e)≤sparsePricePressure part ordinary x p e := by
      apply le_trans _ (sparse_neighborhood_price_pressure_le part ordinary x (fun e => (hx e).1)
        p e (fun h => h.2 rfl))
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => (hx a).1)
      intro a ha
      obtain ⟨hne,hA'⟩ := Finset.mem_erase.mp ha
      simp only [Finset.mem_filter]
      exact ⟨(Finset.mem_inter.mp hA').1,hA a (Finset.mem_inter.mp hA').2,hne⟩
    have hZ : rankLoad z N≤rankLoad x N := Finset.sum_le_sum (fun a _ => hz a)
    by_cases he : e∈N
    · have hE := Finset.sum_erase_add N x he
      change rankLoad x (N.erase e)+x e=rankLoad x N at hE
      linarith only [hE,hH,hZ,(hx e).2]
    · rw [Finset.erase_eq_of_not_mem he] at hH
      linarith only [hH,hZ]
  have hCap : sparsePricePressure part ordinary x p e+sparsePricePressure part ordinary x u e≤k := by
    unfold sparsePricePressure
    rw [← Finset.sum_add_distrib,← hK]
    calc
      _ ≤ ∑ _c : C,(1:ℝ) := Finset.sum_le_sum (fun c _ => by
        let F := sparseOrdinaryFiber part ordinary c e
        let F₁ := @Finset.filter E (p e) (fun a => Classical.propDecidable (p e a)) F
        let F₂ := @Finset.filter E (u e) (fun a => Classical.propDecidable (u e a)) F
        change rankLoad x F₁+rankLoad x F₂≤1
        have hD : Disjoint F₁ F₂ := Finset.disjoint_left.mpr
          (fun a ha hb => by
            simp only [F₁,F₂,Finset.mem_filter] at ha hb
            have hh : q e<q a := hb.2
            rw [ha.2.1] at hh
            exact (lt_irrefl _) hh)
        have hSub : F₁∪F₂⊆F := Finset.union_subset
          (fun a ha => by simp only [F₁,Finset.mem_filter] at ha; exact ha.1)
          (fun a ha => by simp only [F₂,Finset.mem_filter] at ha; exact ha.1)
        have hh := (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun a _ _ => (hx a).1)).trans
          (sparse_ordinary_fiber_unit r part loc hR h0 ordinary hOrd x hX c e)
        rw [Finset.sum_union hD] at hh
        exact hh)
      _ = _ := by simp
  change sparsePricePressure part ordinary x u e≤3*k/5
  change k-9*(k/1000)≤rankLoad z N at hNear
  linarith only [hN,hCap,hNear,hk]

#print axioms sparse_pressure_bound
#print axioms sparse_assigned_cheaper_label_hot
#print axioms sparse_assigned_replacement_not_hot
end
end MatroidBounds
