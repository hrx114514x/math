import Suite.FKSSamplingExecutableOrdinary
import Suite.SamplingSampler

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingRejection LeanSuite.SamplingThinning
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
noncomputable section

theorem rational_den_dvd_of_grid (D : ℕ) (hD : 0<D) (w : ℚ) (h : denominatorGrid D w) :
    w.den∣D := by
  obtain ⟨a,ha⟩ := h
  have hQ : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
  have H : w=Rat.divInt a (D:ℤ) := by
    rw [Rat.divInt_eq_div,Int.cast_natCast]
    exact (eq_div_iff hQ).mpr ha
  rw [H]
  exact Int.ofNat_dvd.mp (Rat.den_dvd a D)

theorem list_common_den_grid_bound (D : ℕ) (hD : 0<D) (w : List ℚ)
    (hW : ∀ a∈w,denominatorGrid D a) :
    commonDen w≤D^w.length := by
  induction w with
  | nil => simp [commonDen]
  | cons a w ih =>
    have HA : a.den≤D := Nat.le_of_dvd hD (rational_den_dvd_of_grid D hD a (hW a List.mem_cons_self))
    have HW := ih (fun v hv=>hW v (List.mem_cons_of_mem _ hv))
    simp only [commonDen,List.map_cons,List.prod_cons,List.length_cons]
    rw [pow_succ,Nat.mul_comm (D^w.length) D]
    exact Nat.mul_le_mul HA HW

/-- The actual ticket allocator has a certified width proportional
to the final common grid's bit width and list length. -/
theorem grid_fair_sampler_expected_bits (D : ℕ) (hD : 0<D) (w : List ℚ)
    (hW : ∀ a∈w,denominatorGrid D a) :
    let A := commonDen w
    ((Nat.clog 2 A:ℕ):ℝ)*
      (∑' k : ℕ, (1-(A:ℝ)/(roundSize A:ℝ))^k)
      ≤2*((Nat.clog 2 D:ℕ):ℝ)*w.length := by
  intro A
  have h1 : Nat.clog 2 A≤Nat.clog 2 D*w.length := by
    apply (Nat.le_pow_iff_clog_le (by decide : 1<(2:ℕ))).mp
    rw [pow_mul]
    exact (list_common_den_grid_bound D hD w hW).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<(2:ℕ)) D) _)
  have H := fair_sampler_expected_bits A (commonDen_pos w)
  have H1 : (Nat.clog 2 A:ℝ)≤(Nat.clog 2 D:ℝ)*(w.length:ℝ) := by exact_mod_cast h1
  exact H.trans (by
    have H2 := mul_le_mul_of_nonneg_left H1 (by norm_num : (0:ℝ)≤2)
    linarith only [H2])

section
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

theorem sampling_list_weights_total (L : List (SamplingAtom E)) :
    (L.map Prod.fst).sum=total L := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [total,ih]

/-- Actual executable ordinary rounding followed by exact fair-bit
rejection has no probability approximation. The bound is on bits
drawn after construction, not a bit-operation count for construction. -/
theorem ordinary_exec_fair_sampler_handoff (ed : E→Finset V) (q : E→ℚ)
    (n : ℕ) (hn : 2≤n) (verts : List V) (hVerts : ∀ v,v∈verts)
    (hE : Fintype.card E≤n) (hr : ∀ e,1≤(ed e).card ∧ (ed e).card≤n)
    (hq : Feasible ed (fun e=>(q e:ℝ))) :
    ∃ (L : List (SamplingAtom E)) (D : ℕ),
      samplingExecOrdinary ed q n verts=some L ∧ SamplingListProbability ed L ∧
      (∀ e,listSampleMarginal e L=rationalDiscount (ed e).card*q e) ∧
      let w := L.map Prod.fst
      let A := commonDen w
      (∀ (i : ℕ) (hi : i<w.length) (hi' : i<(allocate w).length),
        (∑' k : ℕ, ((roundSize A-A:ℕ):ℝ)^k *
            ((allocate w).get ⟨i,hi'⟩:ℝ)/(roundSize A:ℝ)^(k+1))
          =(w.get ⟨i,hi⟩:ℝ)) ∧
      (Nat.clog 2 A:ℝ)*(∑' k : ℕ,(1-(A:ℝ)/(roundSize A:ℝ))^k)
        ≤2*(Nat.clog 2 D:ℝ)*L.length := by
  obtain ⟨L,D,hRun,hLaw,_,hExact,hD,_,hGrid⟩ :=
    sampling_exec_ordinary_correct ed q n hn verts hVerts hE hr hq
  let w := L.map Prod.fst
  have hw (v : ℚ) (hv : v∈w) : 0≤v := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact (hLaw.1 a ha).1
  have hN : w.sum=1 := (sampling_list_weights_total L).trans hLaw.2
  have hGridW (v : ℚ) (hv : v∈w) : denominatorGrid D v := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact hGrid a ha
  refine ⟨L,D,hRun,hLaw,hExact,?_,?_⟩
  · intro i hi hi'
    exact fair_sampler_exact_per_ticket w hw hN i hi hi'
  · simpa only [w,List.length_map] using grid_fair_sampler_expected_bits D hD w hGridW
end

#print axioms ordinary_exec_fair_sampler_handoff
end
end FKS
