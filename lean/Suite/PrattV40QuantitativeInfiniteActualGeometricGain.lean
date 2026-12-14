import Suite.PrattV40QuantitativeInfiniteActualHistoryProjection
import Suite.PrattV40QuantitativeActualSourceGeometricGain
import Suite.PrattV40QuantitativeFixedLongAboveCutoff

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

def SourceInfiniteHistory : ℕ→SourceInfiniteState→Type
  | 0,_ => PUnit
  | n+1,b => Σ u : SourceInfiniteChoice b,SourceInfiniteHistory n u.next

def sourceInfiniteWord :
    (n : ℕ)→(b : SourceInfiniteState)→SourceInfiniteHistory n b→List ℕ
  | 0,_,_ => []
  | n+1,_,t => t.1.m :: sourceInfiniteWord n t.1.next t.2

def sourceInfiniteRestrict (P : Finset ℕ) :
    (n : ℕ)→(b : SourceInfiniteState)→(t : SourceInfiniteHistory n b)→
    sourceWordSmooth P (sourceInfiniteWord n b t)→SourceInfiniteSmoothHistory P n b
  | 0,_,_,_ => PUnit.unit
  | n+1,b,t,h => ⟨⟨t.1,h _ List.mem_cons_self⟩,
      sourceInfiniteRestrict P n t.1.next t.2 (fun m hm=>h m (List.mem_cons_of_mem _ hm))⟩

def sourceInfiniteForget {P : Finset ℕ} :
    (n : ℕ)→(b : SourceInfiniteState)→SourceInfiniteSmoothHistory P n b→SourceInfiniteHistory n b
  | 0,_,_ => PUnit.unit
  | n+1,_,t => ⟨t.1.val,sourceInfiniteForget n t.1.val.next t.2⟩

theorem sourceInfiniteForget_restrict (P : Finset ℕ) :
    ∀ n b (t : SourceInfiniteHistory n b) (h : sourceWordSmooth P (sourceInfiniteWord n b t)),
      sourceInfiniteForget n b (sourceInfiniteRestrict P n b t h)=t := by
  intro n
  induction n with
  | zero => intro b t _; cases t; rfl
  | succ n ih =>
    intro b t h
    rcases t with ⟨u,t⟩
    change (@Sigma.mk (SourceInfiniteChoice b) (fun z=>SourceInfiniteHistory n z.next)
      u (sourceInfiniteForget n u.next (sourceInfiniteRestrict P n u.next t _))) =
      (@Sigma.mk (SourceInfiniteChoice b) (fun z=>SourceInfiniteHistory n z.next) u t)
    rw [ih]

theorem sourceInfiniteRestrict_word (P : Finset ℕ) :
    ∀ n b (t : SourceInfiniteHistory n b) (h : sourceWordSmooth P (sourceInfiniteWord n b t)),
      sourceInfiniteSmoothWord n b (sourceInfiniteRestrict P n b t h)=sourceInfiniteWord n b t := by
  intro n
  induction n with
  | zero => intro b t h; rfl
  | succ n ih =>
    intro b t h
    exact congrArg (List.cons t.1.m) (ih _ _ _)

/-- Any all-prime word event with a bound uniform over sufficiently
large actual finite prime cutoffs inherits that bound exactly. -/
theorem source_infinite_word_event_of_cutoff (N n : ℕ) (b : SourceInfiniteState)
    (E : List ℕ→Prop) (A : ℝ≥0∞)
    (H : ∀ y : ℕ,N≤y→∀ P (hP : ∀ p∈P,p.Prime),
      sourceAllPrimesThrough P y → ∀ a : Pratt.PrattFKLState P,
      (∑' t : SmoothHistory P hP n a,
        if E (smoothHistoryWord hP n a t) then smoothHistoryWeight hP n a t else 0)≤A) :
    (∑' t : SourceInfiniteHistory n b,
      if E (sourceInfiniteWord n b t) then sourceInfiniteWordProbability (sourceInfiniteWord n b t) else 0)≤A := by
  let f (t : SourceInfiniteHistory n b) := if E (sourceInfiniteWord n b t)
    then sourceInfiniteWordProbability (sourceInfiniteWord n b t) else 0
  change (∑' t,f t)≤_
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  let Q := F.biUnion (fun t=>(sourceInfiniteWord n b t).toFinset.biUnion Nat.primeFactors)
  let y := max (Q.sup id) (N)
  let P := sourceCutoffPrimeSet y
  have hP (p : ℕ) (hp : p∈P) : p.Prime := ((sourceCutoffPrimeSet_exact y p).mp hp).1
  have hy : N≤y := le_max_right _ _
  have hRestr (u : F) : sourceWordSmooth P (sourceInfiniteWord n b u.val) := by
    intro m hm p hp
    have hQ : p∈Q := Finset.mem_biUnion.mpr ⟨u.val,u.property,
      Finset.mem_biUnion.mpr ⟨m,List.mem_toFinset.mpr hm,hp⟩⟩
    have hpy : p≤y := (Finset.le_sup (f:=id) hQ).trans (le_max_left _ _)
    exact (sourceCutoffPrimeSet_exact y p).mpr ⟨Nat.prime_of_mem_primeFactors hp,by exact_mod_cast hpy⟩
  let a (u : F) := sourceInfiniteRestrict P n b u.val (hRestr u)
  have ha : Function.Injective a := by
    intro u v he
    apply Subtype.ext
    have H := congrArg (sourceInfiniteForget n b) he
    exact (sourceInfiniteForget_restrict P n b _ _).symm.trans
      (H.trans (sourceInfiniteForget_restrict P n b _ _))
  let g (t : SourceInfiniteSmoothHistory P n b) := if E (sourceInfiniteSmoothWord n b t)
    then sourceInfiniteWordProbability (sourceInfiniteSmoothWord n b t) else 0
  have hSame (u : F) : f u.val=g (a u) := by
    dsimp only [f,g,a]
    rw [sourceInfiniteRestrict_word]
  calc
    _ = ∑ u : F,f u.val := (Finset.sum_coe_sort _ _).symm
    _ = ∑ u : F,g (a u) := Finset.sum_congr rfl (fun u _=>hSame u)
    _ = ∑ u∈Finset.univ.image a,g u := (Finset.sum_image (fun u _ v _ he=>ha he)).symm
    _ ≤ ∑' u,g u := ENNReal.sum_le_tsum _
    _ ≤ _ := (sourceInfiniteSmoothDeficientMass hP n b E).trans
      (H y hy P hP (sourceCutoffPrimeSet_exact y) (sourceInfiniteAtCutoff hP b))

/-- The genuine all-coordinate path law has the same finite-word
small-cost bound. Any finite subevent uses only finitely many prime
factors, so it projects injectively into one actual finite cutoff.
No convergence assumption on infinite-coordinate state projections
is used, and the root state may be arbitrary. -/
theorem source_infinite_actual_geometric_gain :
    ∃ ρ : ℝ,0<ρ ∧ ρ≤1 ∧ ∃ A₀ : ℝ,2≤A₀ ∧
    ∀ j (n : ℕ) (b : SourceInfiniteState),prattStageCap A₀ j≤n →
      (∑' t : SourceInfiniteHistory n b,
        if sourceWordDeficient (prattStageCap A₀ j) ((1+ρ)^j/2) n (sourceInfiniteWord n b t)
        then sourceInfiniteWordProbability (sourceInfiniteWord n b t) else 0)≤
          ENNReal.ofReal (Real.exp (-((n:ℝ)/prattStageCap A₀ j))) := by
  obtain ⟨ρ,hρ,hρ1,A₀,hA₀,H⟩ := actual_source_geometric_gain
  refine ⟨ρ,hρ,hρ1,A₀,hA₀,?_⟩
  intro j n b hn
  let E (w : List ℕ) := sourceWordDeficient (prattStageCap A₀ j) ((1+ρ)^j/2) n w
  apply source_infinite_word_event_of_cutoff (Nat.ceil (prattStageCap A₀ j)) n b E
  intro y hy P hP hPy a
  apply H j y P hP n a hPy _ hn
  exact (Nat.le_ceil _).trans (by exact_mod_cast hy)

#print axioms source_infinite_actual_geometric_gain
end
end QuantitativePratt
