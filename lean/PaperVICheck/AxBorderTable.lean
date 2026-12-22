/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.BorderTable

/-! Axiom check of version 3: every declaration of `PaperVI.BorderTable` must depend on at most
`[propext, Classical.choice, Quot.sound]`. -/

#print axioms PaperVI.rowsB
#print axioms PaperVI.colsB
#print axioms PaperVI.borderB
#print axioms PaperVI.borderC
#print axioms PaperVI.borderB_eq
#print axioms PaperVI.borderC_eq
#print axioms PaperVI.B0_ker
#print axioms PaperVI.rank_eq_four_of_ker
#print axioms PaperVI.border_rank_B
#print axioms PaperVI.border_rank_C
#print axioms PaperVI.le_Mmax_dim3'
#print axioms PaperVI.le_Mmax_X'
#print axioms PaperVI.Mmax_values_0_13_final
