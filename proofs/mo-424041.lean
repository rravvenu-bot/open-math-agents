import OMAStatements.S_mo_424041
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Matrix OMA.S_mo_424041

theorem OMA.solution : type_of% @OMA.S_mo_424041.main := by
  intro n k V b R hd hw x hx
  -- Restricting the rows gives R = B Vᵀ, with B square.
  let B := V.submatrix b id
  have hR : R = B * Vᵀ := rfl
  have hB : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply hd
    rw [hR, Matrix.mul_assoc, Matrix.det_mul, h, zero_mul]
  have cancel (y : Fin k → ℝ) (hy : B *ᵥ y = 0) : y = 0 := by
    have e := congrArg (fun z => B⁻¹ *ᵥ z) hy
    simpa only [mulVec_mulVec, nonsing_inv_mul B hB, one_mulVec, mulVec_zero] using e
  -- The projection annihilates the selected Gram rows, hence all columns of V.
  have hker : R *ᵥ weights R = 0 := by
    unfold weights
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), one_mulVec, sub_self]
  have hv : Vᵀ *ᵥ weights R = 0 := by
    apply cancel
    rw [mulVec_mulVec, ← hR, hker]
  have hz : weights R ⬝ᵥ (V *ᵥ x) = 0 := by
    rw [← dotProduct_transpose_mulVec, hv, dotProduct_zero]
  -- Each summand is nonnegative, and every weight is strictly positive.
  apply cancel
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (f := fun j => weights R j * (V *ᵥ x) j)
    (fun j _ => mul_nonneg (hw j).le (hx j))).mp hz (b i) (Finset.mem_univ _)
  exact (mul_eq_zero.mp hi).resolve_left (hw (b i)).ne'
