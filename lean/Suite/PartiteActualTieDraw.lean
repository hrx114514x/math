import Suite.PartiteActualPartitionEnergy
import Suite.PartiteTiePartition

namespace FKS
open LeanSuite.PartiteVectorMoment (minimum_tie_grouping unretained_choice_count)
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {edges : E→Finset V} {h : E→ℝ} {s : Finset E}

def partitePaletteSize (a : BlockerAssignment edges h s) (f : E) : ℕ :=
  min (edges f).card ((edges (a.shortestTie f)).card+1)

structure PartiteTiePalette (a : BlockerAssignment edges h s) where
  color : ∀ f, {e // e∈a.tieClients f}→Fin (partitePaletteSize a f)
  same_meets : ∀ f (e j : {e // e∈a.tieClients f}), color f e=color f j→
    (edges e.1∩edges j.1).Nonempty

theorem partite_actual_exists_tie_palette (a : BlockerAssignment edges h s)
    (he : ∀ e,(edges e).Nonempty) (hh : ∀ e,0<h e) (hs : MaximalWeight edges h s) :
    Nonempty (PartiteTiePalette a) := by
  classical
  have per (f : E) : ∃ c : {e // e∈a.tieClients f}→Fin (partitePaletteSize a f),
      ∀ e j,c e=c j→(edges e.1∩edges j.1).Nonempty := by
    by_cases T : (a.tieClients f).Nonempty
    · obtain ⟨e,he'⟩:=T
      have rm := (a.shortestTie_spec e f he').1
      obtain ⟨c,H⟩:=minimum_tie_grouping edges h s (a.tieClients f) f (a.shortestTie f)
        rm he (fun i=>(hh i).le) (hh f) hs
        (fun i hi=>by
          have k := (a.mem_tieClients i f).mp hi
          simpa only [k.1] using a.mem i)
        (fun i hi=>((a.mem_tieClients i f).mp hi).2)
      exact ⟨c,fun i j e=>Finset.not_disjoint_iff_nonempty_inter.mp (H i j e)⟩
    · exact ⟨fun e=>False.elim (T ⟨e.1,e.2⟩),fun e _ _=>False.elim (T ⟨e.1,e.2⟩)⟩
  choose c H using per
  exact ⟨⟨c,H⟩⟩

def PartiteTrial (a : BlockerAssignment edges h s) := ∀ f,Fin (partitePaletteSize a f)

noncomputable instance (a : BlockerAssignment edges h s) : Fintype (PartiteTrial a) :=
  inferInstanceAs (Fintype (∀ f,Fin (partitePaletteSize a f)))

theorem partite_palette_size_pos (a : BlockerAssignment edges h s)
    (he : ∀ e,(edges e).Nonempty) (f : E) : 0<partitePaletteSize a f :=
  lt_min (Finset.card_pos.mpr (he f)) (Nat.succ_pos _)

theorem partite_trial_nonempty (a : BlockerAssignment edges h s)
    (he : ∀ e,(edges e).Nonempty) : Nonempty (PartiteTrial a) :=
  ⟨fun f=>⟨0,partite_palette_size_pos a he f⟩⟩

def partiteRetainedAt {a : BlockerAssignment edges h s} (pal : PartiteTiePalette a)
    (trial : PartiteTrial a) (f e : E) : Prop :=
  a.pivot e=f ∧
    (2*loss edges s h e<h f ∨
      ∃ he' : e∈a.tieClients f,pal.color f ⟨e,he'⟩=trial f)

def partiteRetained {a : BlockerAssignment edges h s} (pal : PartiteTiePalette a)
    (trial : PartiteTrial a) (e : E) : Prop :=
  partiteRetainedAt pal trial (a.pivot e) e

noncomputable def partiteDrawLabel {a : BlockerAssignment edges h s} (pal : PartiteTiePalette a)
    (trial : PartiteTrial a) (e : E) : E ⊕ E :=
  open Classical in if partiteRetained pal trial e then Sum.inl (a.pivot e) else Sum.inr e

theorem partite_retained_pair_meets {a : BlockerAssignment edges h s} (pal : PartiteTiePalette a)
    (trial : PartiteTrial a) (he : ∀ e,(edges e).Nonempty)
    (h0 : ∀ e,0≤h e) (hs : MaximalWeight edges h s) (f e j : E)
    (E' : partiteRetainedAt pal trial f e) (J' : partiteRetainedAt pal trial f j) :
    (edges e∩edges j).Nonempty := by
  have imE : f∈blockers edges s e := E'.1 ▸ a.mem e
  have imJ : f∈blockers edges s j := J'.1 ▸ a.mem j
  obtain ⟨_,htE⟩:=E'
  obtain ⟨_,htJ⟩:=J'
  rcases htE with eS|⟨eT,eC⟩ <;> rcases htJ with jS|⟨jT,jC⟩
  · exact (Finset.not_disjoint_iff_nonempty_inter.mp
      (strict_meets_weak_client edges h s f e j he h0 hs imE imJ eS jS.le))
  · exact (Finset.not_disjoint_iff_nonempty_inter.mp
      (strict_meets_weak_client edges h s f e j he h0 hs imE imJ eS ((a.mem_tieClients j f).1 jT).2.le))
  · exact (Finset.not_disjoint_iff_nonempty_inter.mp (fun D=>
      strict_meets_weak_client edges h s f j e he h0 hs imJ imE jS ((a.mem_tieClients e f).1 eT).2.le D.symm))
  · exact pal.same_meets f ⟨e,eT⟩ ⟨j,jT⟩ (eC.trans jC.symm)

theorem partite_actual_draw_partition {a : BlockerAssignment edges h s} (pal : PartiteTiePalette a)
    (trial : PartiteTrial a) (he : ∀ e,(edges e).Nonempty)
    (h0 : ∀ e,0≤h e) (hs : MaximalWeight edges h s) :
    CliquePartition edges (partiteDrawLabel pal trial) := by
  classical
  intro e j H
  by_cases hE : partiteRetained pal trial e <;> by_cases hJ : partiteRetained pal trial j <;>
    simp only [partiteDrawLabel,hE,hJ,if_true,if_false,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl] at H
  · have J' : partiteRetainedAt pal trial (a.pivot e) j := H.symm ▸ hJ
    exact partite_retained_pair_meets pal trial he h0 hs _ e j hE J'
  · subst j
    simpa only [Finset.inter_self] using he e

theorem partite_actual_pivot_retained {a : BlockerAssignment edges h s} (pal : PartiteTiePalette a)
    (trial : PartiteTrial a) (he : ∀ e,(edges e).Nonempty) (hh : ∀ e,0<h e)
    (hm : Matching edges s) {e : E} (hes : e∈s) :
    partiteRetained pal trial e ∧ partiteDrawLabel pal trial e=Sum.inl e := by
  have H := a.pivot_self he hm hes
  have Z : loss edges s h e=0 := by simp [loss,matching_blockers_self he hm hes]
  have T : partiteRetained pal trial e := ⟨rfl,Or.inl (by simpa [H,Z] using hh e)⟩
  exact ⟨T,by simp only [partiteDrawLabel,T,if_pos,H]⟩

#print axioms partite_actual_draw_partition
#print axioms partite_actual_pivot_retained
end
end FKS
