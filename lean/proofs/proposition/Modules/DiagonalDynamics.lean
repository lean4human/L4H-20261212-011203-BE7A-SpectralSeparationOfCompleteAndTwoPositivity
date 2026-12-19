import Amp

open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace SemigroupSpectrum

def entryScale {d : ℕ} (w : Fin d → Fin d → ℂ) : Square d →ₗ[ℂ] Square d where
  toFun A := Matrix.of fun i j => w i j * A i j
  map_add' A B := by
    ext i j
    exact mul_add (w i j) (A i j) (B i j)
  map_smul' c A := by
    ext i j
    change w i j * (c * A i j) = c * (w i j * A i j)
    ring

@[simp] theorem entryScale_apply {d : ℕ} (w : Fin d → Fin d → ℂ) (A : Square d) (i j : Fin d) :
    entryScale w A i j = w i j * A i j := rfl

def scaleAlgHom (d : ℕ) : (Fin d → Fin d → ℂ) →ₐ[ℂ] (Square d →L[ℂ] Square d) where
  toFun w := (entryScale w).toContinuousLinearMap
  map_one' := by ext A i j; exact one_mul (A i j)
  map_mul' w z := by ext A i j; exact mul_assoc (w i j) (z i j) (A i j)
  map_zero' := by ext A i j; exact zero_mul (A i j)
  map_add' w z := by ext A i j; exact add_mul (w i j) (z i j) (A i j)
  commutes' c := by ext A i j; rfl

@[simp] theorem scaleAlgHom_apply {d : ℕ}
    (w : Fin d → Fin d → ℂ) (A : Square d) (i j : Fin d) :
    scaleAlgHom d w A i j = w i j * A i j := rfl

theorem exp_scale (d : ℕ) (w : Fin d → Fin d → ℂ) :
    NormedSpace.exp (scaleAlgHom d w) =
      scaleAlgHom d (fun i j => Complex.exp (w i j)) := by
  ext X i j
  let coord : Square d →ₗ[ℂ] ℂ := {
    toFun := fun Y => Y i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let ev : (Square d →L[ℂ] Square d) →L[ℂ] ℂ :=
    coord.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℂ (Square d) X)
  have hev (T : Square d →L[ℂ] Square d) : ev T = T X i j := rfl
  have hp (n : ℕ) : (scaleAlgHom d w ^ n) X i j = w i j ^ n * X i j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change w i j * (scaleAlgHom d w ^ n) X i j = _
      rw [ih]
      ring
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (scaleAlgHom d w)).mapL ev
  have hz := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (w i j)).mul_right (X i j)
  rw [← congrFun Complex.exp_eq_exp_ℂ (w i j)] at hz
  have hx (n : ℕ) :
      ev (((n.factorial : ℂ)⁻¹) • scaleAlgHom d w ^ n) =
        ((n.factorial : ℂ)⁻¹ • w i j ^ n) * X i j := by
    rw [map_smul, hev, hp]
    simp only [smul_eq_mul, mul_assoc]
  exact hs.unique (by simpa only [hx, scaleAlgHom_apply] using hz)

def phase (d : ℕ) (g : Fin d → ℂ) : Square d →L[ℂ] Square d :=
  scaleAlgHom d fun i j => g i * star (g j)

theorem phase_preserves_trace {d : ℕ} {g : Fin d → ℂ}
    (hg : ∀ i, g i * star (g i) = 1) (X : Square d) :
    (phase d g X).trace = X.trace := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  change g i * star (g i) * X i i = X i i
  rw [hg i, one_mul]

theorem phase_amplifiedPositive {d : ℕ} (k : ℕ) (g : Fin d → ℂ) :
    AmplifiedPositive k (phase d g).toLinearMap := by
  intro X hX
  let D : Joint k d := Matrix.diagonal fun p => g p.2
  have h := hX.mul_mul_conjTranspose_same D
  convert h using 1
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [amplify_apply]
  change g i * star (g j) * X (a, i) (b, j) = (D * X * D.conjTranspose) (a, i) (b, j)
  dsimp only [D]
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change g i * star (g j) * X (a, i) (b, j) = (g i * X (a, i) (b, j)) * star (g j)
  ring

end SemigroupSpectrum
