/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.BorderDelta0

/-! Axiom check: every declaration of `PaperVI.BorderPoly` and `PaperVI.BorderDelta0` must depend on at most
`[propext, Classical.choice, Quot.sound]`. -/

#print axioms PaperVI.rank_eq_card_of_injective
#print axioms PaperVI.injective_of_rank_eq_card
#print axioms PaperVI.exists_rows_det_ne_zero
#print axioms PaperVI.rowPick
#print axioms PaperVI.rowPick_mul
#print axioms PaperVI.exists_left_inv
#print axioms PaperVI.exists_right_inv
#print axioms PaperVI.eq_zero_of_mul_eq_zero
#print axioms PaperVI.exists_poly_left_inv
#print axioms PaperVI.exists_poly_right_inv
#print axioms PaperVI.polyMat_ext
#print axioms PaperVI.map_add_hom
#print axioms PaperVI.map_sub_hom
#print axioms PaperVI.map_one_hom
#print axioms PaperVI.map_add_coeff
#print axioms PaperVI.map_sub_coeff
#print axioms PaperVI.chartMat
#print axioms PaperVI.chartMat_apply
#print axioms PaperVI.chartMat_eval
#print axioms PaperVI.chartMat_coeff_zero
#print axioms PaperVI.chartMat_coeff_one
#print axioms PaperVI.chartMat_coeff_add_two
#print axioms PaperVI.chartMat_add
#print axioms PaperVI.chartMat_zero
#print axioms PaperVI.mapC_coeff_succ
#print axioms PaperVI.coeff_mul_lin
#print axioms PaperVI.coeff_mul_lin_zero
#print axioms PaperVI.coeff_mul_chart_succ
#print axioms PaperVI.coeff_mul_chart_zero
#print axioms PaperVI.coeff_chart_mul_succ
#print axioms PaperVI.coeff_chart_mul_zero
#print axioms PaperVI.mapC_mul_chart
#print axioms PaperVI.chart_mul_mapC
#print axioms PaperVI.coeff_Xpow_chart_succ
#print axioms PaperVI.coeff_Xpow_chart_gt
#print axioms PaperVI.exists_coeff_bound
#print axioms PaperVI.eq_zero_of_coeffs_zero
#print axioms PaperVI.ker_sub_range_of_rank_le
#print axioms PaperVI.pencil_unique
#print axioms PaperVI.local_decomp
#print axioms PaperVI.reduce_step
#print axioms PaperVI.reduce_all
#print axioms PaperVI.pencil_exists
#print axioms PaperVI.vecAW
#print axioms PaperVI.unA
#print axioms PaperVI.unW
#print axioms PaperVI.unA_vecAW
#print axioms PaperVI.unW_vecAW
#print axioms PaperVI.vecAW_un
#print axioms PaperVI.vecAW_zero
#print axioms PaperVI.sysMat
#print axioms PaperVI.sysMat_map
#print axioms PaperVI.sysMat_mulVec
#print axioms PaperVI.sysMat_mulVec_eq_zero
#print axioms PaperVI.lineSys
#print axioms PaperVI.lineSys_eval
#print axioms PaperVI.lineSys_eq_chart
#print axioms PaperVI.coeff_chart_mulVec_succ
#print axioms PaperVI.coeff_chart_mulVec_zero
#print axioms PaperVI.sum_three_line
#print axioms PaperVI.sum_three_line'
#print axioms PaperVI.vec_line_ne_zero
#print axioms PaperVI.vec_line_ne_zero'
#print axioms PaperVI.injective_of_mulVec_eq_zero
#print axioms PaperVI.fromBlocks_sum
#print axioms PaperVI.border_delta0
#print axioms PaperVI.thm13_1_delta0
