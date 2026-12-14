import Suite.FranklV10PartitionCoarsen
import Suite.FranklV10WeightedRow
import Suite.FranklBinaryQueries

namespace FranklV10WeightedBinary
open Finset Real FranklV10WeightedField FranklV10WeightedRow FranklV10PartitionCoarsen
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def powerMean (S : Finset V) (f : Finset V→ℝ) :=
  (∑ a ∈ S.powerset,f a)/(S.powerset.card:ℝ)

theorem powerMean_split (S : Finset V) (v : V) (h : v∈S) (f : Finset V→ℝ) :
    powerMean S f=(powerMean (S.erase v) f+
      powerMean (S.erase v) (fun X => f (insert v X)))/2 := by
  let P := (S.erase v).powerset
  have hf : S.powerset = P ∪ P.image (insert v) := by
    ext X
    rw [mem_powerset,mem_union]
    constructor
    · intro hx
      by_cases hv : v∈X
      · right
        refine mem_image.mpr ⟨X.erase v,mem_powerset.mpr (erase_subset_erase _ hx),?_⟩
        exact insert_erase hv
      · left
        exact mem_powerset.mpr (subset_erase.mpr ⟨hx,hv⟩)
    · rintro (hp|hp)
      · exact (mem_powerset.mp hp).trans (erase_subset _ _)
      · obtain ⟨Y,hY,rfl⟩ := mem_image.mp hp
        exact insert_subset h ((mem_powerset.mp hY).trans (erase_subset _ _))
  have hdis : Disjoint P (P.image (insert v)) := by
    rw [Finset.disjoint_left]
    intro X hX hXI
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hXI
    exact (not_mem_erase _ _) (mem_powerset.mp hX (mem_insert_self ..))
  have hinj : Set.InjOn (fun X : Finset V => insert v X) (P : Set (Finset V)) := by
    intro X hX Y hY H
    have hx : v∉X := fun hh => not_mem_erase _ _ (mem_powerset.mp hX hh)
    have hy : v∉Y := fun hh => not_mem_erase _ _ (mem_powerset.mp hY hh)
    have he := congrArg (fun a : Finset V => a.erase v) H
    simpa [erase_insert,hx,hy] using he
  have hcard : (S.powerset.card:ℝ)=2*(P.card:ℝ) := by
    rw [hf,card_union_of_disjoint hdis,card_image_of_injOn hinj]
    push_cast; ring
  unfold powerMean
  change (∑ x ∈ S.powerset,f x)/(S.powerset.card:ℝ) =
    (((∑ x ∈ P,f x)/(P.card:ℝ))+((∑ x ∈ P,f (insert v x))/(P.card:ℝ)))/2
  rw [hcard,hf,sum_union hdis,sum_image hinj]
  ring

theorem powerMean_mono (S : Finset V) (f g : Finset V→ℝ) (h : ∀ X∈S.powerset,f X≤g X) :
    powerMean S f≤powerMean S g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem powerMean_force (S D : Finset V) (f : Finset V→ℝ) (hf : Monotone f) (hD : D⊆S) :
    powerMean S f≤powerMean (S \ D) (fun X => f (X∪D)) := by
  induction D using Finset.induction_on generalizing S f with
  | empty => simp
  | @insert v D hv ih =>
    have hvS := hD (mem_insert_self ..)
    let g := fun X : Finset V => f (insert v X)
    have hg : Monotone g := by
      intro X Y h
      apply hf
      exact insert_subset (mem_insert_self _ _) (h.trans (subset_insert _ _))
    have h₁ : powerMean S f≤powerMean (S.erase v) g := by
      rw [powerMean_split S v hvS f]
      have hle := powerMean_mono (S.erase v) f g (fun X _ => hf (subset_insert _ _))
      linarith
    apply h₁.trans
    have h₂ := ih (S.erase v) g hg (subset_erase.mpr
      ⟨(subset_insert _ _).trans hD,hv⟩)
    have he : (S.erase v) \ D = S \ insert v D := by ext a; simp [mem_erase,and_left_comm,and_comm,and_assoc]
    rw [he] at h₂
    apply h₂.trans
    apply powerMean_mono
    intro X _
    apply hf
    simp [g,Finset.union_insert]

theorem powerMean_two_branches (S E : Finset V) (v : V) (hE : E⊆S) (hv : v∈E)
    (f : Finset V→ℝ) (hf : Monotone f) :
    2*powerMean S f ≤ powerMean (S.erase v) f+powerMean (S \ E) (fun X => f (X∪E)) := by
  let g := fun X : Finset V => f (insert v X)
  have hg : Monotone g := by
    intro X Y h; apply hf
    exact insert_subset (mem_insert_self _ _) (h.trans (subset_insert _ _))
  have hE' : E.erase v⊆S.erase v := erase_subset_erase _ hE
  have h := powerMean_force (S.erase v) (E.erase v) g hg hE'
  have he : (S.erase v) \ (E.erase v)=S \ E := by
    ext a
    constructor
    · simp [mem_erase]
      tauto
    · intro ha
      have hb := mem_sdiff.mp ha
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hb.2 (h.symm ▸ hv),hb.1⟩,
        fun h => hb.2 (mem_of_mem_erase h)⟩
  rw [he] at h
  have h' : powerMean (S \ E) (fun X => g (X∪E.erase v)) =
      powerMean (S \ E) (fun X => f (X∪E)) := by
    congr 1
    funext X
    unfold g
    congr 1
    rw [← union_insert,insert_erase hv]
  rw [h'] at h
  rw [powerMean_split S v (hE hv) f]
  linarith

theorem branch_partition (S H : Finset V) (E : V→Finset V) {j v : V}
    (hj : j∈H) (hv : v∈E j) (hS : E j⊆S) (f : Finset V→ℝ) :
    partition (S.erase v).powerset (FranklBinary.profile (H.filter (fun i => v∉E i)) E) f +
      partition (S \ E j).powerset
        (FranklBinary.profile (H.filter (fun i => i∉E j)) (fun i => E i \ E j))
        (fun X => f (X∪E j)) ≤ partition S.powerset (FranklBinary.profile H E) f := by
  let A := (S.erase v).powerset
  let B := (S \ E j).powerset
  let B' := B.image (fun X => X∪E j)
  let p := FranklBinary.profile H E
  let q₀ := fun z : Finset V => z.filter (fun i => v∉E i)
  let q₁ := fun z : Finset V => z.filter (fun i => i∉E j)
  have hA : A⊆S.powerset := fun X hX => mem_powerset.mpr ((mem_powerset.mp hX).trans (erase_subset _ _))
  have hB : B'⊆S.powerset := by
    intro X hX
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp hY).trans sdiff_subset) hS)
  have hs : Disjoint (A.image p) (B'.image p) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hz
    obtain ⟨Y,hY,hEq⟩ := mem_image.mp hz'
    obtain ⟨T,_,rfl⟩ := mem_image.mp hY
    have hp : j∈p (T∪E j) := mem_filter.mpr ⟨hj,subset_union_right⟩
    rw [hEq] at hp
    exact (not_mem_erase _ _) (mem_powerset.mp hX ((mem_filter.mp hp).2 hv))
  have h₀ : FranklBinary.profile (H.filter (fun i => v∉E i)) E = q₀∘p := by
    funext X
    ext a
    simp [FranklBinary.profile,p,q₀,and_comm,and_left_comm,and_assoc]
  have h₁ : FranklBinary.profile (H.filter (fun i => i∉E j))
      (fun i => E i \ E j) = (fun X => q₁ (p (X∪E j))) := by
    funext X
    ext a
    have he : (E a \ E j)⊆X ↔ E a⊆X∪E j := by
      constructor
      · intro hh y hy
        by_cases h : y∈E j
        · exact mem_union_right _ h
        · exact mem_union_left _ (hh (mem_sdiff.mpr ⟨hy,h⟩))
      · intro hh y hy
        exact (mem_union.mp (hh (mem_sdiff.mp hy).1)).resolve_right (mem_sdiff.mp hy).2
    simp [FranklBinary.profile,p,q₁,he,and_comm,and_left_comm,and_assoc]
  rw [h₀,h₁]
  have hrel : partition B
      (fun X => q₁ (p (X∪E j))) (fun X => f (X∪E j)) = partition B' (q₁∘p) f :=
    (partition_image B (fun X => X∪E j) (q₁∘p) f).symm
  rw [hrel]
  apply (add_le_add (partition_coarsen A p q₀ f) (partition_coarsen B' p q₁ f)).trans
  unfold partition
  calc
    _ ≤ (∑ z ∈ A.image p,profileWeight S.powerset p f z)+
      ∑ z ∈ B'.image p,profileWeight S.powerset p f z :=
        add_le_add (sum_le_sum (fun z _ => profileWeight_mono hA p f z))
          (sum_le_sum (fun z _ => profileWeight_mono hB p f z))
    _ = ∑ z ∈ A.image p ∪ B'.image p,profileWeight S.powerset p f z := by rw [sum_union hs]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (union_subset (image_subset_image hA) (image_subset_image hB))
      (fun z _ _ => profileWeight_nonneg _ _ _ z)

theorem growth_field_combine {W W₀ W₁ φ φ₀ φ₁ : ℝ}
    (hw : 2*W-2≤W₀+W₁) (hφ : 2*φ≤φ₀+φ₁) :
    exp (log 2*W+φ) ≤ exp (log 2*W₀+φ₀)+exp (log 2*W₁+φ₁) := by
  let a := (log 2*W₀+φ₀)/2
  let b := (log 2*W₁+φ₁)/2
  have hL : 0≤log 2 := log_nonneg (by norm_num)
  have he : log 2*W+φ ≤ a+b+log 2 := by
    dsimp [a,b]
    nlinarith [mul_nonneg hL (sub_nonneg.mpr hw)]
  calc
    _ ≤ exp (a+b+log 2) := exp_monotone he
    _ = 2*exp a*exp b := by rw [exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<2)]; ring
    _ ≤ exp (a+a)+exp (b+b) := by rw [exp_add,exp_add]; nlinarith [sq_nonneg (exp a-exp b)]
    _ = _ := by dsimp [a,b]; ring_nf

theorem weighted_sdr_binary (S H : Finset V) (E : V→Finset V)
    (hh : ∀ i∈H,i∈E i) (hS : ∀ i∈H,E i⊆S)
    (f : Finset V→ℝ) (hf : Monotone f) :
    exp (log 2*FranklBinary.total H E+powerMean S f) ≤
      partition S.powerset (FranklBinary.profile H E) f := by
  induction S using Finset.strongInductionOn generalizing H E f with
  | _ S ih =>
    by_cases hz : H=∅
    · subst H
      have hProf : S.powerset.image (FranklBinary.profile ∅ E) = {∅} := by
        ext z
        constructor
        · rintro h; obtain ⟨X,_,rfl⟩ := mem_image.mp h; simp [FranklBinary.profile]
        · rintro h; simp only [mem_singleton] at h; subst z
          exact mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),by simp [FranklBinary.profile]⟩
      have hF : S.powerset.filter (fun x => FranklBinary.profile ∅ E x = ∅)=S.powerset := by
        ext z; simp [FranklBinary.profile]
      have hp : S∈S.powerset := mem_powerset.mpr (Subset.refl _)
      have hs : S.powerset.Nonempty := ⟨_,hp⟩
      have he : (S.powerset.sup' hs f)=f S := by
        apply le_antisymm
        · exact sup'_le hs f (fun X hX => hf (mem_powerset.mp hX))
        · exact le_sup' f hp
      unfold partition profileWeight
      rw [hProf,sum_singleton,hF,dif_pos hs,he]
      simp only [FranklBinary.total,sum_empty,mul_zero,zero_add,exp_le_exp]
      unfold powerMean
      apply (div_le_iff₀ (by exact_mod_cast (card_pos.mpr hs))).mpr
      calc
        _ ≤ ∑ X ∈ S.powerset,f S := sum_le_sum (fun X hX => hf (mem_powerset.mp hX))
        _ = _ := by simp [nsmul_eq_mul,mul_comm]
    · obtain ⟨j,hj,hshort⟩ := exists_min_image H (fun i => (E i).card) (nonempty_iff_ne_empty.mpr hz)
      have hv := hh j hj
      have hE := hS j hj
      have hjS := hE hv
      let H₀ := H.filter (fun i => j∉E i)
      let H₁ := H.filter (fun i => i∉E j)
      have hs0 : S.erase j ⊂ S := erase_ssubset hjS
      have hs1 : S \ E j ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun he => (mem_sdiff.mp (he.symm ▸ hjS)).2 hv⟩
      have h₀ := ih (S.erase j) hs0 H₀ E
        (fun i hi => hh i (mem_filter.mp hi).1)
        (fun i hi => subset_erase.mpr ⟨hS i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
        f hf
      have hg : Monotone (fun X : Finset V => f (X∪E j)) :=
        fun a b hab => hf (union_subset_union hab (Subset.refl _))
      have h₁ := ih (S \ E j) hs1 H₁ (fun i => E i \ E j)
        (fun i hi => mem_sdiff.mpr ⟨hh i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
        (fun i hi a ha => mem_sdiff.mpr ⟨hS i (mem_filter.mp hi).1 (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩)
        (fun X => f (X∪E j)) hg
      exact (growth_field_combine (FranklBinary.branch_weight H E hv hshort)
        (powerMean_two_branches S (E j) j hE hv f hf)).trans
        ((add_le_add h₀ h₁).trans (branch_partition S H E hj hv hE f))

end
end FranklV10WeightedBinary
#print axioms FranklV10WeightedBinary.weighted_sdr_binary
