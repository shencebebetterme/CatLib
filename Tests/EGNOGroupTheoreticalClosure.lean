/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:36:40 +08:00
-/
import CatLib.FusionCategory.Pointed.GroupQuotient

/-! EGNO 9.7.9, including non-simple units in the quotient. -/

open CategoryTheory MonoidalCategory CatLib CatLib.BlockMorita
open scoped CatLib.SerreSubcategory

universe v
variable {k C D : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category.{v} D]
    [FusionCategory k D] [Category.{v} C] (h : IsGroupTheoreticalFusion k D)

include h in
example [FusionCategory k C] (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal] [F.Full] :
    IsGroupTheoreticalFusion k C := h.of_full F

include h in
example [MultifusionCategory k C] {U : C} [Simple U] (p : Retract U (𝟙_ C))
    (F : D ⥤ C) [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (dom : IsDominant F) :
    letI := blockFusion k p
    IsGroupTheoreticalFusion k (Block p p) := h.quotient_diagonal p F dom

#print axioms DualModuleCategory.reverse_indecomposable
#print axioms DualModuleCategory.diagonal_equivalentCenters
#print axioms HaveEquivalentCenters.exists_restricted_diagonal
#print axioms IsDominant.exists_column_embedding
#print axioms HaveEquivalentCenters.exists_quotient_diagonal
#print axioms IsGroupTheoreticalFusion.of_full
#print axioms IsGroupTheoreticalFusion.subcategory
#print axioms IsGroupTheoreticalFusion.quotient_diagonal
