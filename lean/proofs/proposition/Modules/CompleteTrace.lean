import Amp
import SpectrumTrace

open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace SemigroupSpectrum

private def omega (d : ℕ) : Fin d × Fin d → ℂ :=
  fun p => if p.1 = p.2 then 1 else 0

private theorem omega_star (d : ℕ) (p : Fin d × Fin d) :
    star (omega d p) = omega d p := by
  simp [omega, apply_ite]

private theorem omega_block (d : ℕ) (i j : Fin d) :
    block (Matrix.vecMulVec (omega d) (star (omega d))) i j =
      Matrix.single i j 1 := by
  ext r s
  simp only [block_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    omega, Matrix.single_apply]
  by_cases hir : i = r <;> by_cases hjs : j = s <;>
    simp [hir, hjs]

theorem trace_standard (d : ℕ) (Φ : Square d →ₗ[ℂ] Square d) :
    LinearMap.trace ℂ (Square d) Φ =
      ∑ i : Fin d, ∑ j : Fin d, Φ (Matrix.single i j 1) i j := by
  let b := Matrix.stdBasis ℂ (Fin d) (Fin d)
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b, Matrix.stdBasis_eq_single]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let A := Φ (Matrix.single i j 1)
  change b.repr A (i,j) = A i j
  conv_rhs => rw [← b.sum_repr A]
  rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
  · simp [b, Matrix.stdBasis_eq_single]
  · intro p _ hp
    rcases p with ⟨r, s⟩
    have hn : ¬ (r = i ∧ s = j) := by
      exact fun he => hp (Prod.ext he.1 he.2)
    simp [b, Matrix.stdBasis_eq_single, hn]
  · simp

private theorem omega_pairing (d : ℕ) (Φ : Square d →ₗ[ℂ] Square d) :
    dotProduct (star (omega d))
        (Matrix.mulVec (amplify d Φ (Matrix.vecMulVec (omega d) (star (omega d)))) (omega d)) =
      LinearMap.trace ℂ (Square d) Φ := by
  rw [trace_standard]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, omega_star]
  simp [omega, omega_block]

theorem supertrace_nonneg_of_d_positive (d : ℕ)
    (Φ : Square d →ₗ[ℂ] Square d) (h : AmplifiedPositive d Φ) :
    0 ≤ (LinearMap.trace ℂ (Square d) Φ).re := by
  have hp := h _ (Matrix.posSemidef_vecMulVec_self_star (omega d))
  apply (Complex.nonneg_iff.mp ?_).1
  rw [← omega_pairing]
  exact hp.dotProduct_mulVec_nonneg _

end SemigroupSpectrum
