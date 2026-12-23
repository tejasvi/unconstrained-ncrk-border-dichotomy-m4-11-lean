/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.EveryField

/-! Axiom check: every declaration of `PaperVI.EveryField` must depend on at most
`[propext, Classical.choice, Quot.sound]`. -/

#print axioms PaperVI.bc_span
#print axioms PaperVI.bc_dsum
#print axioms PaperVI.crk_bc_spanM
#print axioms PaperVI.wit_dim3
#print axioms PaperVI.crk_bc_Xsp
#print axioms PaperVI.MF
#print axioms PaperVI.MF_eq
#print axioms PaperVI.MF_ub
#print axioms PaperVI.MF_values
