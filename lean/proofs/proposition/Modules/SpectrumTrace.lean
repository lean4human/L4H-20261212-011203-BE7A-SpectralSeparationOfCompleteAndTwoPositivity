import Mathlib

open scoped Matrix.Norms.L2Operator
open Polynomial

namespace SemigroupSpectrum

theorem det_aeval_eq_of_charpoly_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : A.charpoly = B.charpoly) (p : ℂ[X]) :
    (aeval A p).det = (aeval B p).det := by
  let f : ℂ[X] →* ℂ := Matrix.detMonoidHom.comp (aeval A).toMonoidHom
  let g : ℂ[X] →* ℂ := Matrix.detMonoidHom.comp (aeval B).toMonoidHom
  change f p = g p
  have hC (a : ℂ) : f (C a) = g (C a) := by simp [f, g]
  have hX (a : ℂ) : f (X - C a) = g (X - C a) := by
    have he := congrArg (fun q : ℂ[X] => q.eval a) h
    change A.charpoly.eval a = B.charpoly.eval a at he
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly] at he
    change (aeval A (X - C a)).det = (aeval B (X - C a)).det
    rw [map_sub, map_sub, aeval_X, aeval_X, aeval_C, aeval_C]
    rw [← neg_sub (algebraMap ℂ (Matrix n n ℂ) a) A,
      ← neg_sub (algebraMap ℂ (Matrix n n ℂ) a) B, Matrix.det_neg, Matrix.det_neg]
    exact congrArg ((-1 : ℂ) ^ Fintype.card n * ·) he
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  conv_rhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  rw [map_mul, map_mul, hC, map_multiset_prod, map_multiset_prod]
  simp only [Multiset.map_map, Function.comp_def, hX]

theorem charpoly_pow_eq_of_charpoly_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : A.charpoly = B.charpoly) (m : ℕ) :
    (A ^ m).charpoly = (B ^ m).charpoly := by
  apply Polynomial.funext
  intro a
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
  have he := det_aeval_eq_of_charpoly_eq h (C a - X ^ m)
  rw [map_sub, map_sub, map_pow, map_pow, aeval_C, aeval_C, aeval_X, aeval_X] at he
  exact he

theorem trace_pow_eq_of_charpoly_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : A.charpoly = B.charpoly) (m : ℕ) :
    (A ^ m).trace = (B ^ m).trace := by
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_eq_neg_charpoly_nextCoeff,
    charpoly_pow_eq_of_charpoly_eq h]

end SemigroupSpectrum

namespace SemigroupSpectrum

noncomputable def traceCLM {n : Type*} [Fintype n] [DecidableEq n] :
    ((Matrix n n ℂ) →L[ℂ] Matrix n n ℂ) →L[ℂ] ℂ :=
  ((LinearMap.trace ℂ (Matrix n n ℂ)).comp
    LinearMap.toContinuousLinearMap.symm.toLinearMap).toContinuousLinearMap

@[simp] theorem traceCLM_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) :
    traceCLM A = LinearMap.trace ℂ (Matrix n n ℂ) A.toLinearMap := rfl

theorem clm_pow_toLinearMap {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) (m : ℕ) :
    (A ^ m).toLinearMap = A.toLinearMap ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    change (A ^ m).toLinearMap * A.toLinearMap = _
    rw [ih]

theorem traceCLM_pow_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ →L[ℂ] Matrix n n ℂ}
    (h : A.toLinearMap.charpoly = B.toLinearMap.charpoly) (m : ℕ) :
    traceCLM (A ^ m) = traceCLM (B ^ m) := by
  let b := Matrix.stdBasis ℂ n n
  have hM : (LinearMap.toMatrix b b A.toLinearMap).charpoly =
      (LinearMap.toMatrix b b B.toLinearMap).charpoly := by
    simpa only [LinearMap.charpoly_toMatrix] using h
  simp only [traceCLM_apply, clm_pow_toLinearMap]
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b]
  change (LinearMap.toMatrixAlgEquiv b (A.toLinearMap ^ m)).trace =
    (LinearMap.toMatrixAlgEquiv b (B.toLinearMap ^ m)).trace
  rw [map_pow, map_pow]
  exact trace_pow_eq_of_charpoly_eq hM m

theorem traceCLM_exp_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ →L[ℂ] Matrix n n ℂ}
    (h : A.toLinearMap.charpoly = B.toLinearMap.charpoly) :
    traceCLM (NormedSpace.exp A) = traceCLM (NormedSpace.exp B) := by
  have hA := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL traceCLM
  have hB := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).mapL traceCLM
  have heq (m : ℕ) :
      traceCLM (((m.factorial : ℂ)⁻¹) • A ^ m) = traceCLM (((m.factorial : ℂ)⁻¹) • B ^ m) := by
    simp only [map_smul, traceCLM_pow_eq h]
  exact hA.unique (by simpa only [heq] using hB)

end SemigroupSpectrum
