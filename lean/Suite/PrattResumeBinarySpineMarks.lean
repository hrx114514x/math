import Suite.PrattResumeBinarySpineSplit
namespace Pratt
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1200000

def binaryUncurry {I J : Type*} (x : I → J → ℝ) (p : I × J) : ℝ := x p.1 p.2
def binaryCurry {I J : Type*} (x : I × J → ℝ) (i : I) (j : J) : ℝ := x (i,j)

theorem binaryUncurry_measurable {I J : Type*} :
    Measurable (binaryUncurry : (I → J → ℝ) → (I × J → ℝ)) :=
  measurable_pi_lambda _ fun p=>(measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

theorem binaryCurry_measurable {I J : Type*} :
    Measurable (binaryCurry : (I × J → ℝ) → (I → J → ℝ)) :=
  measurable_pi_lambda _ fun i=>measurable_pi_lambda _ fun j=>measurable_pi_apply (i,j)

theorem binaryUncurry_map {I J : Type*} :
    (Measure.infinitePi (fun _ : I=>binaryIID J)).map binaryUncurry=binaryIID (I×J) := by
  classical
  unfold binaryIID
  apply Measure.eq_infinitePi
  intro s t ht
  let A := s.image Prod.fst
  let C (i : I) := (s.filter fun p=>p.1=i).image Prod.snd
  have mc (i : I) (j : J) : j∈C i ↔ (i,j)∈s := by
    constructor
    · intro h
      obtain ⟨⟨i',j'⟩,hp,eqj⟩ := Finset.mem_image.mp h
      obtain ⟨hs,eqi⟩ := Finset.mem_filter.mp hp
      change i'=i at eqi
      change j'=j at eqj
      simpa [eqi,eqj] using hs
    · intro h
      exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩
  have hc (i : I) : ∀ j∈C i,MeasurableSet (t (i,j)) := fun j hj=>ht _ ((mc i j).mp hj)
  have F : binaryUncurry ⁻¹' (Set.pi (↑s : Set (I×J)) t) =
    Set.pi (↑A : Set I) (fun i=>Set.pi (↑(C i) : Set J) (fun j=>t (i,j))) := by
    ext x
    change (∀ p∈s,x p.1 p.2∈t p) ↔ ∀ i∈A,∀ j∈C i,x i j∈t (i,j)
    exact ⟨fun h i _ j hj=>h _ ((mc i j).mp hj),fun h p hp=>
      h p.1 (Finset.mem_image_of_mem _ hp) p.2 ((mc p.1 p.2).mpr hp)⟩
  rw [Measure.map_apply binaryUncurry_measurable (MeasurableSet.pi (Finset.countable_toSet _) ht),
    F,Measure.infinitePi_pi _ (fun i _=>MeasurableSet.pi (Finset.countable_toSet _) (hc i))]
  simp_rw [Measure.infinitePi_pi _ (hc _)]
  rw [←Finset.prod_fiberwise_of_maps_to (t:=A)
     (fun p hp=>Finset.mem_image_of_mem Prod.fst hp) (fun p=>prattBinaryUnitUniform (t p))]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨_,ei⟩ := Finset.mem_filter.mp hp
    have ep : (i,p.2)=p := Prod.ext ei.symm rfl
    rw [ep]
  · intro p hp q hq e
    exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) e

theorem binaryCurry_map {I J : Type*} :
    (binaryIID (I×J)).map binaryCurry=Measure.infinitePi (fun _ : I=>binaryIID J) := by
  rw [←binaryUncurry_map,Measure.map_map binaryCurry_measurable binaryUncurry_measurable]
  have e : binaryCurry ∘ binaryUncurry = (id : (I→J→ℝ) → (I→J→ℝ)) := by funext x; rfl
  rw [e,Measure.map_id]

def prattIIDMapped (I : Type*) {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsProbabilityMeasure μ] (f : A→B) (hf : Measurable f) : Measure (I→B) :=
  letI : IsProbabilityMeasure (μ.map f) := isProbabilityMeasure_map hf.aemeasurable
  Measure.infinitePi (fun _ : I=>μ.map f)

theorem pratt_infinitePi_map_coordinate {I A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsProbabilityMeasure μ] (f : A→B) (hf : Measurable f) :
    (Measure.infinitePi (fun _ : I=>μ)).map (fun x i=>f (x i)) =
      prattIIDMapped I μ f hf := by
  unfold prattIIDMapped
  letI : IsProbabilityMeasure (μ.map f) := isProbabilityMeasure_map hf.aemeasurable
  apply Measure.eq_infinitePi
  intro s t ht
  have m : Measurable (fun (x : I→A) i=>f (x i)) :=
    measurable_pi_lambda _ fun i=>hf.comp (measurable_pi_apply i)
  rw [Measure.map_apply m (MeasurableSet.pi (Finset.countable_toSet _) ht)]
  have e : (fun (x : I→A) i=>f (x i)) ⁻¹' (Set.pi (↑s : Set I) t) =
    Set.pi (↑s : Set I) (fun i=>f⁻¹' t i) := rfl
  rw [e,Measure.infinitePi_pi _ (fun i hi=>hf (ht i hi))]
  exact Finset.prod_congr rfl fun i hi=>(Measure.map_apply hf (ht i hi)).symm

theorem binarySpineMarks_map (Z : (List Bool→ℝ)→ℝ) (hZ : Measurable Z) :
    (binaryIID (List Bool)).map (fun ω=>((binarySpineSplit ω).1,
      fun n=>Z (binaryCurry (binarySpineSplit ω).2 n))) =
      (binaryIID ℕ).prod (prattIIDMapped ℕ (binaryIID (List Bool)) Z hZ) := by
  let M : (ℕ × List Bool→ℝ)→(ℕ→ℝ) := fun x n=>Z (binaryCurry x n)
  have mc : Measurable M := (measurable_pi_lambda _ (fun n=>hZ.comp (measurable_pi_apply n))).comp
    (binaryCurry_measurable (I:=ℕ) (J:=List Bool))
  have e : (fun ω=>((binarySpineSplit ω).1,fun n=>Z (binaryCurry (binarySpineSplit ω).2 n))) =
    Prod.map id M ∘ binarySpineSplit := rfl
  rw [e,←Measure.map_map (measurable_id.prodMap mc) binarySpineSplit_preserving.measurable,
    binarySpineSplit_preserving.map_eq,←Measure.map_prod_map _ _ measurable_id mc,Measure.map_id]
  congr 1
  change (binaryIID (ℕ × List Bool)).map
    ((fun (x : ℕ→List Bool→ℝ) n=>Z (x n)) ∘ binaryCurry) = _
  have mG : Measurable (fun (x : ℕ→List Bool→ℝ) n=>Z (x n)) :=
    measurable_pi_lambda _ fun n=>hZ.comp (measurable_pi_apply n)
  rw [←Measure.map_map mG binaryCurry_measurable,binaryCurry_map,pratt_infinitePi_map_coordinate _ _ hZ]

#print axioms binarySpineMarks_map
end
end Pratt
