/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:55:50 +08:00
-/
module

public import CatLib.FusionCategory.Center.LagrangianRank
public import CatLib.Models.FiniteGroupRepresentations.Dimension

/-! # Recognizing the full representation category by a representing object -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {H : Type u} [Group H] [Finite H]
    [NeZero (Nat.card H : k)] {C : Type*} [Category* C] [FusionCategory k C]
    (F : C ⥤ FDRep k H) [F.Monoidal] [F.Additive]

/-- If Z represents the underlying vector spaces then the global
dimension of the source is the dimension of End(Z). -/
theorem dimension_of_representing (Z : C)
    (rep : ∀ P, Module.finrank k (Z ⟶ P) = Module.finrank k (F.obj P)) :
    fusionGlobalFPDim (C := C) k = Module.finrank k (Z ⟶ Z) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have eq (P : C) : fusionFPDim k P = Module.finrank k (Z ⟶ P) := by
    rw [← fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
      (Functor.Monoidal.εIso F).symm, fusionFPDim_eq_finrank, rep]
  rw [← eq Z,fusionFPDim_sum_simples]
  rw [fusionGlobalFPDim_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sq,simple_hom_finrank_swap k,eq]

/-- The regular dimension test for essential surjectivity. -/
theorem equivalence_of_representing [F.Linear k] [F.Full] [F.Faithful] (Z : C)
    (rep : ∀ P, Module.finrank k (Z ⟶ P) = Module.finrank k (F.obj P))
    (dim : Module.finrank k (Z ⟶ Z) = Nat.card H) : F.IsEquivalence := by
  apply FusionImage.isEquivalence_of_globalFPDim k _ (.ofFullyFaithful F)
  rw [dimension_of_representing k F Z rep,dim,globalFPDim]

end CatLib.FiniteGroupRepresentations
