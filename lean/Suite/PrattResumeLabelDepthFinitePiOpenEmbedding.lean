import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Data.Fin.Tuple.Basic
namespace Pratt
open Filter Set Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

def prattLabelFinSuccHomeomorph (X : Type*) [TopologicalSpace X] (n : ℕ) :
    (Fin (n+1)→X) ≃ₜ (X×(Fin n→X)) := by
  let e := (Fin.insertNthEquiv (fun _ : Fin (n+1)=>X) 0).symm
  refine ⟨e,?_,?_⟩
  · change Continuous (fun f : Fin (n+1)→X=>(f 0,fun i : Fin n=>f i.succ))
    exact (continuous_apply 0).prodMk (continuous_pi (fun i=>continuous_apply i.succ))
  · have he : ⇑e.symm = (fun z : X×(Fin n→X)=>Fin.cons z.1 z.2) := by
      funext z
      simp [e,Fin.insertNthEquiv,Fin.insertNth_zero]
    change Continuous (⇑e.symm)
    rw [he]
    exact continuous_pi (fun i=>Fin.cases
      (by simpa only [Fin.cons_zero] using continuous_fst)
      (fun j=>by simpa only [Fin.cons_succ] using (continuous_apply j).comp continuous_snd) i)

theorem pratt_label_finite_pi_open_embedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X→Y)
    (he : Topology.IsOpenEmbedding e) (n : ℕ) :
    Topology.IsOpenEmbedding (fun z : Fin n→X=>fun i=>e (z i)) := by
  induction n with
  | zero =>
    have hc : Continuous (fun z : Fin 0→X=>fun i=>e (z i)) :=
      continuous_pi (fun i=>Fin.elim0 i)
    have hi : Function.Injective (fun z : Fin 0→X=>fun i=>e (z i)) := fun _ _ _=>Subsingleton.elim _ _
    have hs : Function.Surjective (fun z : Fin 0→X=>fun i=>e (z i)) := fun _=>⟨Fin.elim0,Subsingleton.elim _ _⟩
    let q : (Fin 0→X) ≃ (Fin 0→Y) := Equiv.ofBijective _ ⟨hi,hs⟩
    let r : (Fin 0→X) ≃ₜ (Fin 0→Y) := ⟨q,hc,continuous_pi (fun i=>Fin.elim0 i)⟩
    exact r.isOpenEmbedding
  | succ n ih =>
    let a := prattLabelFinSuccHomeomorph X n
    let b := prattLabelFinSuccHomeomorph Y n
    have h : (fun z : Fin (n+1)→X=>fun i=>e (z i))=
      b.symm ∘ (Prod.map e (fun z : Fin n→X=>fun i=>e (z i))) ∘ a := by
      funext z i
      have hb (x : Y×(Fin n→Y)) : b.symm x=Fin.cons x.1 x.2 := by
        simp [b,prattLabelFinSuccHomeomorph,Fin.insertNth_zero,Fin.consEquiv]
      have ha : a z=(z 0,fun j : Fin n=>z j.succ) := rfl
      change e (z i)=b.symm ((Prod.map e (fun v : Fin n→X=>fun j=>e (v j))) (a z)) i
      rw [hb,ha]
      exact Fin.cases (by simp) (fun j=>by simp) i
    rw [h]
    exact b.symm.isOpenEmbedding.comp ((he.prodMap ih).comp a.isOpenEmbedding)

#print axioms pratt_label_finite_pi_open_embedding
end
end Pratt
