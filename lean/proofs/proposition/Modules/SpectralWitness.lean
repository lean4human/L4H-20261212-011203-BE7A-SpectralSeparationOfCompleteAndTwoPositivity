import DiagonalDynamics
import CompleteTrace
import Reduction

open scoped ComplexOrder Matrix.Norms.L2Operator Topology

noncomputable section

namespace SemigroupSpectrum

private def energy (i : Fin 4) : ℝ := if i.val < 2 then 0 else Real.pi

private def phaseArgument (t : ℝ) (i : Fin 4) : ℂ := (↑(t * energy i) : ℂ) * Complex.I

def phaseVector (t : ℝ) (i : Fin 4) : ℂ := Complex.exp (phaseArgument t i)

private theorem star_phaseArgument (t : ℝ) (i : Fin 4) :
    star (phaseArgument t i) = -phaseArgument t i := by
  simp [phaseArgument]

private theorem phaseVector_star (t : ℝ) (i : Fin 4) :
    star (phaseVector t i) = Complex.exp (-phaseArgument t i) := by
  rw [phaseVector, Complex.star_def, ← Complex.exp_conj]
  rw [← Complex.star_def, star_phaseArgument]

theorem phaseVector_normalized (t : ℝ) (i : Fin 4) :
    phaseVector t i * star (phaseVector t i) = 1 := by
  rw [phaseVector_star, phaseVector, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private def frequency (i j : Fin 4) : ℂ := phaseArgument 1 i - phaseArgument 1 j

def J : Square 4 →L[ℂ] Square 4 := scaleAlgHom 4 frequency

theorem exp_J (t : ℝ) :
    NormedSpace.exp (t • J) = phase 4 (phaseVector t) := by
  have ht : t • J = scaleAlgHom 4 (fun i j => phaseArgument t i - phaseArgument t j) := by
    ext X i j
    change (↑t : ℂ) * (frequency i j * X i j) =
      (phaseArgument t i - phaseArgument t j) * X i j
    simp only [frequency, phaseArgument, Complex.ofReal_mul, one_mul]
    ring
  rw [ht, exp_scale]
  unfold phase
  congr 1
  funext i j
  rw [sub_eq_add_neg, Complex.exp_add, ← phaseVector_star]
  rfl

def U : Square 4 →L[ℂ] Square 4 := phase 4 (phaseVector 1)

private theorem phaseVector_one (i : Fin 4) :
    phaseVector 1 i = if i.val < 2 then 1 else -1 := by
  unfold phaseVector phaseArgument energy
  rw [one_mul]
  split_ifs <;> simp [Complex.exp_pi_mul_I]

private theorem U_square_apply : U * U = 1 := by
  ext X i j
  change phaseVector 1 i * star (phaseVector 1 j) *
      (phaseVector 1 i * star (phaseVector 1 j) * X i j) = X i j
  rw [phaseVector_one, phaseVector_one]
  split_ifs <;> simp

def jump : Square 4 →L[ℂ] Square 4 := U * R.toContinuousLinearMap

theorem jump_amplifiedPositive : AmplifiedPositive 2 jump.toLinearMap :=
  (phase_amplifiedPositive 2 (phaseVector 1)).comp amplifiedPositive_R

theorem jump_preserves_trace (X : Square 4) : (jump X).trace = X.trace := by
  change (phase 4 (phaseVector 1) (R X)).trace = X.trace
  rw [phase_preserves_trace (phaseVector_normalized 1), trace_R]

private theorem trace_J_apply (X : Square 4) : (J X).trace = 0 := by
  simp [Matrix.trace, J, frequency]

theorem commute_J_jump : Commute J jump := by
  show J * jump = jump * J
  ext X i j
  change frequency i j * (phaseVector 1 i * star (phaseVector 1 j) * R X i j) =
    phaseVector 1 i * star (phaseVector 1 j) * R (J X) i j
  rw [R_apply, R_apply, trace_J_apply]
  change _ = phaseVector 1 i * star (phaseVector 1 j) *
    ((2 * 0 * (1 : Square 4) i j - frequency i j * X i j) / 7)
  by_cases hij : i = j
  · subst j
    simp [frequency]
  · rw [Matrix.one_apply_ne hij]
    ring

private theorem trace_U : traceCLM U = 0 := by
  rw [traceCLM_apply, trace_standard]
  change (∑ i : Fin 4, ∑ j : Fin 4, phaseVector 1 i * star (phaseVector 1 j) *
    Matrix.single i j (1 : ℂ) i j) = 0
  simp only [Matrix.single_apply_same, mul_one, phaseVector_one]
  norm_num [Fin.sum_univ_four]

private theorem trace_R_clm : traceCLM R.toContinuousLinearMap = (-8 : ℂ) / 7 := by
  rw [traceCLM_apply]
  change LinearMap.trace ℂ (Square 4) R = _
  rw [trace_standard]
  simp only [R_apply, Matrix.single_apply_same]
  norm_num [Fin.sum_univ_four, Matrix.one_apply, Matrix.trace_single_eq_same, Matrix.trace_single_eq_of_ne]

def generator (ε : ℝ) : Square 4 →L[ℂ] Square 4 :=
  J + ε • (jump - 1)

theorem exp_generator (t ε : ℝ) :
    NormedSpace.exp (t • generator ε) =
      NormedSpace.exp (t • J) * NormedSpace.exp ((t * ε) • (jump - 1)) := by
  unfold generator
  rw [smul_add, smul_smul]
  let : NormedAlgebra ℚ (Square 4 →L[ℂ] Square 4) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Square 4 →L[ℂ] Square 4)
  have cc : Commute (t • J) ((t * ε) • (jump - 1)) := by
    have base := commute_J_jump.sub_right (Commute.one_right J)
    show (t • J) * ((t * ε) • (jump - 1)) = ((t * ε) • (jump - 1)) * (t • J)
    apply ContinuousLinearMap.ext
    intro X
    simp only [mul_apply_eq_comp, smul_apply,
      ContinuousLinearMap.map_smul_of_tower, smul_smul]
    rw [mul_comm t (t * ε)]
    exact congrArg (fun T : Square 4 →L[ℂ] Square 4 => ((t * ε) * t) • T X) base.eq
  exact NormedSpace.exp_add_of_commute (𝔸 := Square 4 →L[ℂ] Square 4) cc

end SemigroupSpectrum

namespace SemigroupSpectrum

private def tracePath (ε : ℝ) : ℝ :=
  (traceCLM (U * NormedSpace.exp (ε • (jump - 1)))).re

private theorem tracePath_zero : tracePath 0 = 0 := by
  unfold tracePath
  have hz : (0 : ℝ) • (jump - 1) = 0 := by
    apply ContinuousLinearMap.ext
    intro X
    change (0 : ℝ) • ((jump - 1) X) = 0
    simp
  rw [hz, NormedSpace.exp_zero, mul_one, trace_U]
  rfl

private theorem tracePath_deriv : HasDerivAt tracePath (-(8 : ℝ) / 7) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (jump - 1) (0 : ℝ)
  have h₁ := h.const_mul U
  let observe : (Square 4 →L[ℂ] Square 4) →L[ℝ] ℝ :=
    Complex.reCLM.comp (traceCLM.restrictScalars ℝ)
  have h₀ : HasDerivAt (fun y : ℝ => U * NormedSpace.exp (y • (jump - 1)))
      (U * (jump - 1)) 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using h₁
  have h₂ := HasFDerivAt.comp_hasDerivAt
    (f := fun y : ℝ => U * NormedSpace.exp (y • (jump - 1)))
    (l := observe) (0 : ℝ) observe.hasFDerivAt h₀
  have hu : U * (jump - 1) = R.toContinuousLinearMap - U := by
    rw [mul_sub, jump, ← mul_assoc, U_square_apply, one_mul, mul_one]
  have hcalc : (traceCLM (U * (jump - 1))).re = -(8 : ℝ) / 7 := by
    rw [hu, map_sub, trace_R_clm, trace_U, sub_zero]
    norm_num
  change HasDerivAt tracePath ((traceCLM (U * (jump - 1))).re) 0 at h₂
  rwa [hcalc] at h₂

theorem exists_negative_trace :
    ∃ ε : ℝ, 0 < ε ∧ (traceCLM (NormedSpace.exp (generator ε))).re < 0 := by
  have hn : deriv tracePath 0 < 0 := by rw [tracePath_deriv.deriv]; norm_num
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_neg hn tracePath_zero
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ tracePath ε < 0 := by
    filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with ε he (hε : 0 < ε)
    refine ⟨hε, ?_⟩
    rw [← sign_eq_neg_one_iff, he, sign_eq_neg_one_iff]
    linarith
  obtain ⟨ε, hε, ht⟩ := hev.exists
  refine ⟨ε, hε, ?_⟩
  rw [← one_smul ℝ (generator ε), exp_generator, exp_J, one_mul]
  exact ht

end SemigroupSpectrum
