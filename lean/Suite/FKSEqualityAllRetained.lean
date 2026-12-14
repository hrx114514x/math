import Suite.FKSEqualityGapLaw
import Suite.FKSExpectation

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  [Fintype C] [DecidableEq C]

theorem cliqueMass_marginal_le_one (ed : E → Finset V) (label : E → C)
    (hcl : CliquePartition ed label) (p : Finset E → ℝ) (hp : Law ed p) (c : C) :
    cliqueMass label (marginal p) c ≤ 1 := by
  classical
  let F (e : E) : ℝ := if label e=c then 1 else 0
  have Heq : (∑ e, marginal p e*F e) = cliqueMass label (marginal p) c := by
    simp [F,cliqueMass,mul_ite,Finset.sum_filter]
  rw [← Heq,← expected_additive_statistic]
  have H (m : Finset E) : p m*(∑ e ∈ m,F e) ≤ p m := by
    by_cases Hzero : p m=0
    · simp [Hzero]
    have hpos : 0 < p m := lt_of_le_of_ne (hp.1 m) (Ne.symm Hzero)
    have Hmatch := hp.2.2 m hpos
    let m' := m.filter (fun e => label e=c)
    have Hcard : m'.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro e he f hf
      have he' := Finset.mem_filter.mp he
      have hf' := Finset.mem_filter.mp hf
      by_contra H
      exact (Finset.not_disjoint_iff_nonempty_inter.mpr (hcl e f (he'.2.trans hf'.2.symm)))
        (Hmatch e he'.1 f hf'.1 H)
    have Heq' : (∑ e ∈ m,F e) = m'.card := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one]
      simp only [m', Finset.sum_filter, F]
    rw [Heq']
    have hcard : (m'.card:ℝ) ≤ 1 := by exact_mod_cast Hcard
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hcard (hp.1 m)
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun m _ => H m)).trans_eq hp.2.1

variable {ed : E → Finset V} {h : E → ℝ} {s : Finset E}

theorem BlockerAssignment.retained_clique_total
    (a : BlockerAssignment ed h s) (c : E → Option V) (y : E → ℝ)
    (hkeep : ∀ e, a.retained c e) :
    (∑ f ∈ s,cliqueMass (a.partLabel c) y (Sum.inl f)) = ∑ e,y e := by
  classical
  unfold cliqueMass
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [BlockerAssignment.partLabel,if_pos (hkeep e),Sum.inl.injEq]
  have hp : a.pivot e ∈ s := (Finset.mem_filter.mp (a.mem e)).1
  simp [eq_comm,hp]

/-- When no label is unretained for any positive-weight first draw,
each retained clique has mass one. Both the count of pivots and the law
marginal identity are used, rather than assuming all partitions have the
same number of parts. -/
theorem law_retained_cliques_saturate
    (ed : E → Finset V) (h : E → ℝ) (p : Finset E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hp : Law ed p) (hopt : ∀ s, 0 < p s → MaximalWeight ed h s)
    (A : ∀ s, 0 < p s → BlockerAssignment ed h s)
    (hkeep : ∀ s hs c, c ∈ (A s hs).allTieChoices → ∀ e, (A s hs).retained c e)
    (s : Finset E) (hs : 0 < p s) (c : E → Option V) (hc : c ∈ (A s hs).allTieChoices)
    (f : E) (hf : f ∈ s) :
    cliqueMass ((A s hs).partLabel c) (marginal p) (Sum.inl f)=1 := by
  classical
  let y := marginal p
  let mass := ∑ e,y e
  have hz (s' : Finset E) (hs' : 0 < p s') : mass ≤ s'.card := by
    let A' := A s' hs'
    obtain ⟨c',hc'⟩ := A'.allTieChoices_nonempty
    change (∑ e,y e) ≤ (s'.card:ℝ)
    rw [← A'.retained_clique_total c' y (hkeep s' hs' c' hc')]
    have H := Finset.sum_le_sum (s:=s') (fun f _ =>
      cliqueMass_marginal_le_one ed (A'.partLabel c') (A'.retained_partition c' he hh (hopt s' hs'))
        p hp (Sum.inl f))
    simpa using H
  have hzero : (∑ m, p m*((m.card:ℝ)-mass))=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    rw [expected_card,← Finset.sum_mul,hp.2.1,one_mul]
    change mass - mass = 0
    exact sub_self _
  have hn (m : Finset E) : 0 ≤ p m*((m.card:ℝ)-mass) := by
    by_cases H : p m=0
    · simp [H]
    · exact mul_nonneg (hp.1 m) (sub_nonneg.mpr (hz m (lt_of_le_of_ne (hp.1 m) (Ne.symm H))))
  have HM := Finset.single_le_sum (s := (Finset.univ : Finset (Finset E))) (fun m _ => hn m)
    (Finset.mem_univ s)
  rw [hzero] at HM
  have hh' : (s.card:ℝ) ≤ mass := by
    have H' := nonpos_of_mul_nonpos_right HM hs
    linarith only [H']
  let R (g : E) := cliqueMass ((A s hs).partLabel c) y (Sum.inl g)
  have Hl (g : E) : R g ≤ 1 :=
    cliqueMass_marginal_le_one ed ((A s hs).partLabel c) ((A s hs).retained_partition c he hh (hopt s hs))
      p hp _
  change R f=1
  by_contra! Hbad
  have Hlt := lt_of_le_of_ne (Hl f) Hbad
  have HH := Finset.sum_lt_sum (s:=s) (fun g _ => Hl g) ⟨f,hf,Hlt⟩
  change (∑ g ∈ s,cliqueMass ((A s hs).partLabel c) y (Sum.inl g)) < ∑ g∈s,(1:ℝ) at HH
  rw [(A s hs).retained_clique_total c y (hkeep s hs c hc)] at HH
  have Hbad' : mass < (s.card:ℝ) := by simpa [mass] using HH
  exact (not_lt_of_ge hh') Hbad'

#print axioms cliqueMass_marginal_le_one
#print axioms law_retained_cliques_saturate
end
end FKS
