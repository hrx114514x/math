import Suite.FranklV22ShiftRatEntropy
namespace FranklV22YZBreakpoints
open Real FranklV22ShiftRatEntropy FranklV22ShiftEntropyConcave
structure Env where
  x : ℚ
  elo : ℚ
  ehi : ℚ
  flo : ℚ
  fhi : ℚ
  glo : ℚ
  ghi : ℚ
  zlo : ℚ
  zhi : ℚ
def envs : List Env := [
⟨0,0,0,0,0,0,0,0,0⟩,
⟨0.02,0.098039111,0.098039116,0.019799645,0.019799655,0.059409916,0.059409921,0.309965042,0.309965055⟩,
⟨0.5,0.693147178,0.693147183,0.36167946,0.361679472,0.749890086,0.749890091,0.588705008,0.588705015⟩,
⟨0.55,0.688138811,0.688138816,0.379453556,0.379453568,0.782922528,0.782922533,0.556473236,0.556473243⟩,
⟨0.59,0.676858544,0.676858549,0.39042356,0.390423573,0.803904546,0.803904551,0.526794078,0.526794085⟩,
⟨0.62,0.664064124,0.664064129,0.396563234,0.396563247,0.816196734,0.816196739,0.502338894,0.502338901⟩,
⟨0.66,0.641035475,0.64103548,0.401668336,0.401668349,0.827544179,0.827544184,0.466853359,0.466853366⟩,
⟨0.69,0.619100662,0.619100667,0.402932484,0.402932497,0.831867971,0.831867976,0.438088122,0.438088129⟩,
⟨0.708,0.603932748,0.603932753,0.402523023,0.402523037,0.83255269,0.832552695,0.41993852,0.419938526⟩,
⟨0.77,0.539276339,0.539276344,0.393319093,0.393319108,0.822061827,0.822061832,0.352183981,0.352183987⟩,
⟨0.85,0.422709085,0.42270909,0.357811135,0.357811152,0.768489837,0.768489842,0.251806198,0.251806205⟩,
⟨0.9,0.325082971,0.325082976,0.314525645,0.314525665,0.697296896,0.697296901,0.180300572,0.180300578⟩,
⟨0.925,0.266384461,0.266384466,0.282815626,0.282815647,0.642515813,0.642515818,0.141346503,0.141346509⟩,
⟨0.95,0.198515241,0.198515246,0.240050052,0.240050077,0.565291895,0.5652919,0.099628116,0.099628123⟩,
⟨0.975,0.116906847,0.116906852,0.176911023,0.176911055,0.44347586,0.443475865,0.054061732,0.054061739⟩,
⟨0.99,0.056001532,0.056001537,0.115036329,0.115036377,0.312489478,0.312489483,0.02366464,0.023664646⟩,
⟨0.993,0.041708356,0.041708361,0.096840313,0.096840369,0.271025362,0.271025367,0.01708679,0.017086796⟩,
⟨0.998,0.014427212,0.014427217,0.052354118,0.052354219,0.161417968,0.161417973,0.005371629,0.005371635⟩,
⟨1,0,0,0,0,0,0,0,0⟩
]
def Env.valid (v : Env) : Prop :=
  0≤v.x ∧ v.x≤1 ∧
  FranklV22ShiftRatEntropy.valid v.x ∧ FranklV22ShiftRatEntropy.valid (v.x^2) ∧
  v.elo≤Hlo v.x ∧ Hhi v.x≤v.ehi ∧
  0≤v.flo ∧ v.flo^2≤2*v.x*v.elo-Hhi (v.x^2) ∧
  0≤v.fhi ∧ 2*v.x*v.ehi-Hlo (v.x^2)≤v.fhi^2 ∧
  0≤v.glo ∧ v.glo^2≤Hlo (v.x^2) ∧
  0≤v.ghi ∧ Hhi (v.x^2)≤v.ghi^2 ∧
  0≤v.zlo ∧ v.zlo^2≤(1-v.x)*v.elo ∧
  0≤v.zhi ∧ (1-v.x)*v.ehi≤v.zhi^2
instance (v : Env) : Decidable v.valid := by unfold Env.valid; infer_instance
set_option maxRecDepth 30000 in
theorem all_envs_valid : envs.all (fun v => decide v.valid)=true := by native_decide
noncomputable def f (x : ℝ) := sqrt (2*x*h x-h (x^2))
noncomputable def g (x : ℝ) := sqrt (h (x^2))
noncomputable def z (x : ℝ) := sqrt ((1-x)*h x)
theorem enclosure (v : Env) (hv : v.valid) :
    ((v.elo:ℝ) ≤ h (v.x:ℝ) ∧ h (v.x:ℝ) ≤ (v.ehi:ℝ)) ∧
    ((v.flo:ℝ) ≤ f (v.x:ℝ) ∧ f (v.x:ℝ) ≤ (v.fhi:ℝ)) ∧
    ((v.glo:ℝ) ≤ g (v.x:ℝ) ∧ g (v.x:ℝ) ≤ (v.ghi:ℝ)) ∧
    ((v.zlo:ℝ) ≤ z (v.x:ℝ) ∧ z (v.x:ℝ) ≤ (v.zhi:ℝ)) := by
  obtain ⟨hx,hx1,ha,hb,hel,heu,hfl,hf1,hfu,hf2,hgl,hg1,hgu,hg2,hzl,hz1,hzu,hz2⟩ := hv
  have e := bounded_h v.x ha
  have ee := bounded_h (v.x^2) hb
  rw [Rat.cast_pow] at ee
  have el : (v.elo:ℝ) ≤ h (v.x:ℝ) := (Rat.cast_le.mpr hel).trans e.1
  have eu : h (v.x:ℝ) ≤ (v.ehi:ℝ) := e.2.trans (Rat.cast_le.mpr heu)
  have hx' : (0:ℝ) ≤ (v.x:ℝ) := Rat.cast_nonneg.mpr hx
  have hx1' : (v.x:ℝ) ≤ 1 := by exact_mod_cast hx1
  refine ⟨⟨el,eu⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · unfold f
    have hh : (v.flo:ℝ)^2 ≤ ((2*v.x*v.elo-Hhi (v.x^2):ℚ):ℝ) := by exact_mod_cast hf1
    push_cast at hh
    exact le_sqrt_of_sq_le (hh.trans
      (sub_le_sub (mul_le_mul_of_nonneg_left el (by positivity)) ee.2))
  · unfold f
    have hh : ((2*v.x*v.ehi-Hlo (v.x^2):ℚ):ℝ) ≤ (v.fhi:ℝ)^2 := by exact_mod_cast hf2
    push_cast at hh
    exact sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr hfu,
      (sub_le_sub (mul_le_mul_of_nonneg_left eu (by positivity)) ee.1).trans hh⟩
  · unfold g
    have hh : (v.glo:ℝ)^2 ≤ (Hlo (v.x^2):ℝ) := by exact_mod_cast hg1
    push_cast at hh
    exact le_sqrt_of_sq_le (hh.trans ee.1)
  · unfold g
    have hh : (Hhi (v.x^2):ℝ) ≤ (v.ghi:ℝ)^2 := by exact_mod_cast hg2
    push_cast at hh
    exact sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr hgu,ee.2.trans hh⟩
  · unfold z
    have hh : (v.zlo:ℝ)^2 ≤ (((1-v.x)*v.elo:ℚ):ℝ) := by exact_mod_cast hz1
    push_cast at hh
    exact le_sqrt_of_sq_le (hh.trans (mul_le_mul_of_nonneg_left el (sub_nonneg.mpr hx1')))
  · unfold z
    have hh : (((1-v.x)*v.ehi:ℚ):ℝ) ≤ (v.zhi:ℝ)^2 := by exact_mod_cast hz2
    push_cast at hh
    exact sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr hzu,
      (mul_le_mul_of_nonneg_left eu (sub_nonneg.mpr hx1')).trans hh⟩
end FranklV22YZBreakpoints
#print axioms FranklV22YZBreakpoints.enclosure
