import Suite.PPTProductZerosFullSparkUnextendible
import Suite.PPTProductZerosProjectedFullSpark

namespace LeanSuite.PPTSlot
open Matrix Finset
open scoped Matrix BigOperators ComplexOrder

noncomputable def pencilActualProjectedPoint {b : ℕ} (n : ℕ)
    (Z : ℂ × ℂ × ℂ × (Fin b→ℂ)) : PencilInputPowerHist n→ℂ :=
  (pencilInputSymInclusionC n)ᴴ *ᵥ pencilInputPureTensor (growingSeedChart Z.2.1 Z.2.2.1)

theorem pencil_actual_projected_point_nonzero {b : ℕ} (n : ℕ)
    (Z : ℂ × ℂ × ℂ × (Fin b→ℂ)) :
    pencilActualProjectedPoint n Z≠0 := by
  let u : Fin n→Fin 3 := fun _=>2
  let a : PencilInputPowerHist n := ⟨pencilInputPowersCounts u,⟨u,rfl⟩⟩
  have H0 : a.val 0=0 := by
    change (univ.filter (fun _ : Fin n=>(2:Fin 3)=0)).card=0
    simp
  have H1 : a.val 1=0 := by
    change (univ.filter (fun _ : Fin n=>(2:Fin 3)=1)).card=0
    simp
  intro bad
  have Eq := congrFun bad a
  change ((pencilInputSymInclusionC n)ᴴ *ᵥ
    pencilInputPureTensor (growingSeedChart Z.2.1 Z.2.2.1)) a=0 at Eq
  rw [pencil_actual_chart_projected_coordinate,H0,H1,pow_zero,pow_zero,one_mul,mul_one] at Eq
  have P : 0<Real.sqrt ((pencilInputPowerFiber a).card:ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.mpr (pencilInputPowerFiber_pos a))
  exact P.ne' (by exact_mod_cast Eq)

theorem pencil_actual_projected_point_real {b : ℕ} (n : ℕ)
    (Z : ℂ × ℂ × ℂ × (Fin b→ℂ)) (HZ : star Z=Z) :
    star (pencilActualProjectedPoint n Z)=pencilActualProjectedPoint n Z := by
  have Ha := congrArg (fun z : ℂ × ℂ × ℂ × (Fin b→ℂ)=>z.2.1) HZ
  have Ht := congrArg (fun z : ℂ × ℂ × ℂ × (Fin b→ℂ)=>z.2.2.1) HZ
  change star Z.2.1=Z.2.1 at Ha
  change star Z.2.2.1=Z.2.2.1 at Ht
  funext a
  simp only [Pi.star_apply,pencilActualProjectedPoint,pencil_actual_chart_projected_coordinate,
    Complex.star_def,map_mul,map_pow,Complex.conj_ofReal]
  rw [show (starRingEnd ℂ) Z.2.1=Z.2.1 from Ha, show (starRingEnd ℂ) Z.2.2.1=Z.2.2.1 from Ht]

/-- The actual projected panel satisfies the original unextendibility
condition for arbitrary nonzero complex input amplitudes. -/
theorem pencil_original_projected_panel_unextendible {r s : ℕ}
    (hr : 0<r) (hs : 0<s) (H : r+s+1≤r*s)
    (Z : Sym2 (Fin (r+s))→ℂ × ℂ × ℂ × (Fin (r+s)→ℂ))
    (D : ∀ n : Fin (r+s),∀ q : Sym2 (Fin (n.val+1))↪Sym2 (Fin (r+s)),
      seedFamilyMonomialDet (pencilTriangleExponents n.val) q Z≠0)
    (u : PencilInputPowerHist r→ℂ) (v : PencilInputPowerHist s→ℂ)
    (U : u≠0) (V : v≠0) :
    ∃ i, (∑ a,pencilActualProjectedPoint r (Z i) a*star (u a))*
      (∑ b,pencilActualProjectedPoint s (Z i) b*star (v b))≠0 := by
  classical
  have Hr : r<r+s := by omega
  have Hs : s<r+s := by omega
  apply pencil_two_full_spark_lists_unextendible
    (fun i=>pencilActualProjectedPoint r (Z i)) (fun i=>pencilActualProjectedPoint s (Z i))
  · exact fun e=>pencil_actual_projected_minor_nonzero Z (D ⟨r,Hr⟩) e
  · exact fun e=>pencil_actual_projected_minor_nonzero Z (D ⟨s,Hs⟩) e
  · rw [pencil_input_symmetric_dimension,pencil_input_symmetric_dimension,Sym2.card,Fintype.card_fin]
    exact pencil_original_rectangle_card r s H
  · intro NE
    apply U
    funext a
    have T := congrArg star (congrFun NE a)
    simpa only [star_star,Pi.zero_apply,star_zero] using T
  · intro NE
    apply V
    funext a
    have T := congrArg star (congrFun NE a)
    simpa only [star_star,Pi.zero_apply,star_zero] using T

end LeanSuite.PPTSlot
#print axioms LeanSuite.PPTSlot.pencil_actual_projected_point_nonzero
#print axioms LeanSuite.PPTSlot.pencil_actual_projected_point_real
#print axioms LeanSuite.PPTSlot.pencil_original_projected_panel_unextendible
