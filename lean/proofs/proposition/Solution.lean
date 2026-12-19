import Target
import SpectralWitness
import JumpSemigroup

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open SemigroupSpectrum

private theorem generator_trace (ε t : ℝ) (X : Square 4) :
    (NormedSpace.exp (t • generator ε) X).trace = X.trace := by
  rw [exp_generator, exp_J, mul_apply_eq_comp]
  rw [phase_preserves_trace (phaseVector_normalized t)]
  exact trace_exp_jump jump_preserves_trace (t * ε) X

private theorem generator_amplifiedPositive (ε t : ℝ) (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    AmplifiedPositive 2 (NormedSpace.exp (t • generator ε)).toLinearMap := by
  rw [exp_generator, exp_J]
  exact (phase_amplifiedPositive 2 (phaseVector t)).comp
    (amplifiedPositive_exp_jump jump_amplifiedPositive (mul_nonneg ht hε))

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨ε, hε, hn⟩ := exists_negative_trace
  refine ⟨4, by decide, (generator ε).toLinearMap, ?_, ?_, ?_⟩
  · intro t _ X
    exact generator_trace ε t X
  · intro t ht X hX
    exact generator_amplifiedPositive ε t hε.le ht X hX
  · intro K _ hK hpoly
    have hpos : AmplifiedPositive 4 (NormedSpace.exp K.toContinuousLinearMap).toLinearMap := by
      intro X hX
      have hy := hK 4 (by decide) 1 zero_le_one X hX
      change (amplify 4 (NormedSpace.exp ((1 : ℝ) • K.toContinuousLinearMap)).toLinearMap X).PosSemidef at hy
      rwa [one_smul] at hy
    have htr := supertrace_nonneg_of_d_positive 4 _ hpos
    have heq : traceCLM (NormedSpace.exp K.toContinuousLinearMap) =
        traceCLM (NormedSpace.exp (generator ε)) := traceCLM_exp_eq hpoly
    change 0 ≤ (traceCLM (NormedSpace.exp K.toContinuousLinearMap)).re at htr
    rw [heq] at htr
    exact (not_lt_of_ge htr) hn
