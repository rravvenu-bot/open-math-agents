import OMAStatements.S_mo_291544

theorem OMA.solution : type_of% @OMA.S_mo_291544.main := by
  intro A x
  have h (a b : ℝ) : a*b ≤ ((a+b)/2)^2 := by nlinarith [sq_nonneg (a-b)]
  refine (h _ _).trans_eq ?_
  congr 1
  simp [Matrix.det_fin_three]
  ring
