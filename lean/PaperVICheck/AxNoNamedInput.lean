/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVI.NoNamedInput
import PaperVI.AnyFieldSR

/-! Axiom check of version 2: every declaration of `PaperVI.NoNamedInput` and `PaperVI.AnyFieldSR`, and the theorems
of the included modules of the Paper VII Lean record that they use, must depend on at most
`[propext, Classical.choice, Quot.sound]`. -/

#print axioms PaperVI.base5_holds
#print axioms PaperVI.crk_top_one
#print axioms PaperVI.ncrk_le_17_final
#print axioms PaperVI.ncrk_le_16_final
#print axioms PaperVI.ncrkLe17_holds
#print axioms PaperVI.core9_holds
#print axioms PaperVI.ncrk_le_20_final
#print axioms PaperVI.ncrk_le_21_final
#print axioms PaperVI.thm12_2_final
#print axioms PaperVI.ncrk_eleven_exact_final
#print axioms PaperVI.ncrk_twelve_exact_final
#print axioms PaperVI.ncrk_thirteen_exact_final
#print axioms PaperVI.Mmax_eleven_eq_final
#print axioms PaperVI.Mmax_twelve_eq_final
#print axioms PaperVI.Mmax_thirteen_eq_final
#print axioms PaperVI.h13Base'_holds
#print axioms PaperVI.h13Base_holds
#print axioms PaperVI.h17Base'_holds
#print axioms PaperVI.h17Base_holds
#print axioms PaperVI.ncrk_le_H13s_final
#print axioms PaperVI.Mmax_le_H13s_final
#print axioms PaperVI.ncrk_le_H17s_final
#print axioms PaperVI.Mmax_le_H17s_final
#print axioms PaperVI.ncrk_le_H17s_anyField
#print axioms PaperVI.sliceRank_le_H17s
#print axioms PaperVI.ncrk_le_H13s_anyField
#print axioms PaperVII.base5
#print axioms PaperVII.base8
#print axioms PaperVII.crk_le_ncrk'
#print axioms PaperVII.ncrk_le_smallBound
#print axioms PaperVII.special_14
#print axioms PaperVII.special_16
#print axioms PaperVII.special_17
#print axioms PaperIII.ncrk_le_ncrk_bc
#print axioms PaperIII.sliceRank_le_ncrk
#print axioms PaperIII.genRank_eq_crk
