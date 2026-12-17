/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:25:06 +08:00
-/
import CatLib.TensorCategory.Tannaka.Reconstruction
import CatLib.TensorCategory.Braided.SymmetricFusion

/-! # Clients of Tannakian reconstruction

The group is identified with tensor automorphisms of the supplied functor.
The equivalence recovers precisely that functor after forgetting the action.
-/

open CategoryTheory CatLib CatLib.Tannaka
noncomputable section

universe u v w

section
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [SymmetricFusionCategory k C]
    (F : C ⥤ ModuleCat.{w} k) [F.Braided] (h : IsFiberFunctor k F)

include h in
example : Finite (TensorAut F) := finite_tensorAut h

variable [IsAlgClosed k] [CharZero k]

include h in
example : ∃ (G : Type w) (_ : Group G), Finite G ∧ Nonempty (G ≃* TensorAut F) ∧
    ∃ E : LinearBraidedEquivalence k C (FDRep k G),
      E.equiv.functor ⋙ Action.forget (FGModuleCat k) G ⋙ (ModuleCat.isFG k).ι = F :=
  reconstruct h (IsMultifusionCategory.semisimple (k := k))

example : IsTannakian k C ↔ ∃ (G : Type w) (_ : Group G), Finite G ∧
    Nonempty (LinearBraidedEquivalence k C (FDRep k G)) :=
  isTannakian_iff_exists_fdRep k C
end

#print axioms Tannaka.character_separates
#print axioms Tannaka.coderivation_groupLike
#print axioms Tannaka.Representative.basis
#print axioms Tannaka.reconstruct
#print axioms CatLib.isTannakian_iff_exists_fdRep
