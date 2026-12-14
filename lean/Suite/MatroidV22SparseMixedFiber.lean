import Suite.MatroidV22SparseMixedEqualityObstruction

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B V W : Type} [Fintype C] [DecidableEq C] [DecidableEq W]

/-- Actual product-support fibers collapse if their slot geometry is rigid.
Equality of copy coordinates except for one is translated to rank
equality in all the other colors by the copy-rank realization. -/
theorem sparse_mixed_product_fibers_injective
    (w : E×(C→B×V)→ℝ)
    (hUpdate : ∀ e (a a' : C→B×V) (c : C),0<w (e,a) → 0<w (e,a') →
      0<w (e,Function.update a c (a' c)))
    (hd : 3≤Fintype.card C)
    (r : C→Finset {a // 0<w a}→ℕ)
    (s : C→{a // 0<w a}→W)
    (hR : ∀ c S,r c S=(S.image (s c)).card)
    (hAgree : ∀ a b : {a // 0<w a},a.val.1=b.val.1 → ∀ c,
      a.val.2 c=b.val.2 c → r c {a,b}≤1)
    (hDiff : ∀ a b : {a // 0<w a},a.val.1=b.val.1 → ∀ c,
      a.val.2 c≠b.val.2 c → r c {a,b}>1)
    (hRigid : ∀ a b i j l,i≠j → s i a=s i b → s j a=s j b → s l a=s l b) :
    Function.Injective (fun a : {a // 0<w a} => a.val.1) := by
  classical
  intro a b h
  change a.val.1=b.val.1 at h
  apply Subtype.ext
  apply Prod.ext h
  funext c
  by_contra hn
  have hB : 0<w (a.val.1,b.val.2) := by
    rw [h]
    exact b.property
  let f : {a // 0<w a} := ⟨(a.val.1,Function.update a.val.2 c (b.val.2 c)),
    hUpdate a.val.1 a.val.2 b.val.2 c a.property hB⟩
  have hSize : 2≤((Finset.univ : Finset C).erase c).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1<((Finset.univ : Finset C).erase c).card by omega)
  have hSame (i : C) (hi : i∈(Finset.univ : Finset C).erase c) : s i a=s i f := by
    have hA : a.val.2 i=f.val.2 i := by
      simp only [f,Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hh := hAgree a f rfl i hA
    rw [hR] at hh
    exact Finset.card_le_one.mp hh _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
      _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hh := hRigid a f i j c hij (hSame i hi) (hSame j hj)
  have hN : a.val.2 c≠f.val.2 c := by simpa only [f,Function.update_self] using hn
  have ht := hDiff a f rfl c hN
  rw [hR] at ht
  simp [hh] at ht

#print axioms sparse_mixed_product_fibers_injective
end
end MatroidBounds
