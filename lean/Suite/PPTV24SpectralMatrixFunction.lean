import Suite.PPTV24SpectralEntropyDiagonal
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ

def spectralMatrixFunction (f : ℝ→ℝ) (X : M) (h : X.IsHermitian) : M :=
  let U : M := h.eigenvectorUnitary
  U*Matrix.diagonal (Complex.ofReal∘f∘h.eigenvalues)*Uᴴ

theorem functional_diagonalization_unique (f : ℝ→ℝ) (X U V : M) (x y : A→ℝ)
    (u : U*Uᴴ=1) (u' : Uᴴ*U=1) (v : V*Vᴴ=1) (v' : Vᴴ*V=1)
    (hU : X=U*Matrix.diagonal (Complex.ofReal∘x)*Uᴴ)
    (hV : X=V*Matrix.diagonal (Complex.ofReal∘y)*Vᴴ) :
    U*Matrix.diagonal (Complex.ofReal∘f∘x)*Uᴴ=V*Matrix.diagonal (Complex.ofReal∘f∘y)*Vᴴ := by
  let Dx := Matrix.diagonal (Complex.ofReal∘x)
  let Dy := Matrix.diagonal (Complex.ofReal∘y)
  let W := Vᴴ*U
  have eU : X*U=U*Dx := by rw [hU,Matrix.mul_assoc _ Uᴴ U,u',mul_one]
  have eV : Vᴴ*X=Dy*Vᴴ := by
    rw [hV,←Matrix.mul_assoc Vᴴ (V*Dy) Vᴴ,←Matrix.mul_assoc Vᴴ V Dy,v',one_mul]
  have e : Dy*W=W*Dx := by
    dsimp [W]
    rw [←Matrix.mul_assoc Dy,←eV,Matrix.mul_assoc, eU,←Matrix.mul_assoc]
  let Fx := Matrix.diagonal (Complex.ofReal∘f∘x)
  let Fy := Matrix.diagonal (Complex.ofReal∘f∘y)
  have k : Fy*W=W*Fx := by
    ext i j
    have p := congrFun (congrFun e i) j
    simp only [Dy,Dx,Matrix.diagonal_mul,Matrix.mul_diagonal,Function.comp_apply] at p
    simp only [Fy,Fx,Matrix.diagonal_mul,Matrix.mul_diagonal,Function.comp_apply]
    by_cases q : y i=x j
    · simp [q,mul_comm]
    · have nz : (↑(y i):ℂ)-(↑(x j):ℂ)≠0 := by
        rw [←Complex.ofReal_sub]
        exact_mod_cast sub_ne_zero.mpr q
      have z : ((↑(y i):ℂ)-(↑(x j):ℂ))*W i j=0 := by rw [sub_mul,p,mul_comm,sub_self]
      simp [(mul_eq_zero.mp z).resolve_left nz]
  change U*Fx*Uᴴ=V*Fy*Vᴴ
  calc
    _ = V*(W*Fx)*Uᴴ := by dsimp [W]; rw [←Matrix.mul_assoc V (Vᴴ*U) Fx,
        ←Matrix.mul_assoc V Vᴴ U,v,one_mul]
    _ = V*(Fy*W)*Uᴴ := by rw [k]
    _ = _ := by dsimp [W]; rw [←Matrix.mul_assoc V Fy (Vᴴ*U),
        ←Matrix.mul_assoc (V*Fy) Vᴴ U,
        Matrix.mul_assoc ((V*Fy)*Vᴴ) U Uᴴ,u,mul_one]

theorem spectralMatrixFunction_from_diagonalization (f : ℝ→ℝ) (X : M) (h : X.IsHermitian)
    (U : M) (u : U*Uᴴ=1) (u' : Uᴴ*U=1) (x : A→ℝ)
    (e : X=U*Matrix.diagonal (Complex.ofReal∘x)*Uᴴ) :
    spectralMatrixFunction f X h=U*Matrix.diagonal (Complex.ofReal∘f∘x)*Uᴴ := by
  apply functional_diagonalization_unique f X _ U h.eigenvalues x
    (Matrix.mem_unitaryGroup_iff.mp h.eigenvectorUnitary.property)
    (Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property) u u' h.spectral_theorem e

theorem spectral_trace_against_function (f : ℝ→ℝ) (X : M) (h : X.IsHermitian) :
    (X*spectralMatrixFunction f X h).trace.re=∑ i,h.eigenvalues i*f (h.eigenvalues i) := by
  let U : M := h.eigenvectorUnitary
  have u' : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property
  have u : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp h.eigenvectorUnitary.property
  let D := Matrix.diagonal (Complex.ofReal∘h.eigenvalues)
  let E := Matrix.diagonal (Complex.ofReal∘f∘h.eigenvalues)
  have e : (X*spectralMatrixFunction f X h).trace=(D*E).trace := by
    change (X*(U*E*Uᴴ)).trace=_
    conv_lhs => rw [show X=U*D*Uᴴ from h.spectral_theorem]
    rw [Matrix.trace_mul_comm _ (U*E*Uᴴ)]
    simp only [←Matrix.mul_assoc]
    rw [Matrix.mul_assoc (U*E) Uᴴ U,u',mul_one,Matrix.trace_mul_comm _ Uᴴ,
      Matrix.mul_assoc U E D,←Matrix.mul_assoc Uᴴ U (E*D),u',Matrix.one_mul,Matrix.trace_mul_comm]
  rw [e,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum]
  simp [D,E,Complex.mul_re]

#print axioms spectralMatrixFunction_from_diagonalization
#print axioms spectral_trace_against_function
end
end LeanSuite.PPTSlot
