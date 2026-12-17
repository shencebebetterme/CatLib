/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:28:52 +08:00
-/
module

public import CatLib.FusionCategory.Morita.TranslationDifference

/-!
# Realizing changes of central comparison by bimodule equivalences

Given two comparisons `a,b` of central translations on an invertible
bimodule `M`, there is a bimodule autoequivalence intertwining them, unique
up to bimodule isomorphism. The proof computes the change as the monodromy
of a unique invertible object of `Z(C)`.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §§5, 8.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory.HasInverse
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] linearModule

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D} (h : M.HasInverse)
    {F : Center C ⥤ Center Dᴹᵒᵖ} [F.Monoidal] (a b : CentralTranslationComparison M.carrier F)
include h

/-- Every change of comparison is realized by an actual bimodule equivalence. -/
theorem exists_translation_equivalence :
    ∃ T : BimoduleCategoryEquivalence C D M.carrier M.carrier, a.PreservedBy b T.functor := by
  obtain ⟨s,hs,_⟩ := h.translation_difference a b
  let u := (FusionCenter.centerMonodromyEquiv k C).symm s
  let W := (fromSkeleton (Center C)).obj u.val
  have w : IsTensorInvertible W := TensorIdentityAut.invertibleRepresentative u
  obtain ⟨T,hT⟩ := M.centralEndofunctor_equivalence w
  refine ⟨T, ?_⟩
  rw [hT, M.centralEndofunctor_preserves_iff_monodromy a b w]
  have eq : ((isTensorInvertible_iff_isUnit W).mp w).unit = u :=
    Units.ext (toSkeleton_fromSkeleton_obj u.val)
  rw [eq, show FusionCenter.centerMonodromyEquiv k C u = s from
    (FusionCenter.centerMonodromyEquiv k C).apply_symm_apply s]
  exact hs

variable {a b}

/-- Bimodule autoequivalences inducing the same comparison are isomorphic
with both lineators. The isomorphism itself need not be unique. -/
theorem translation_equivalence_unique
    {T U : BimoduleCategoryEquivalence C D M.carrier M.carrier}
    (hT : a.PreservedBy b T.functor) (hU : a.PreservedBy b U.functor) :
    Nonempty (T.functor ≅ U.functor) := by
  obtain ⟨Z,z,⟨i⟩⟩ := h.exists_invertible_translation T
  obtain ⟨W,w,⟨j⟩⟩ := h.exists_invertible_translation U
  have hz := (M.centralEndofunctor_preserves_iff_monodromy a b z).mp (hT.of_iso i.symm)
  have hw := (M.centralEndofunctor_preserves_iff_monodromy a b w).mp (hU.of_iso j.symm)
  have eq := (FusionCenter.centerMonodromyEquiv k C).injective
    ((h.translation_difference a b).unique hz hw)
  obtain ⟨l⟩ := (h.central_iso_iff Z W).mpr (toSkeleton_eq_toSkeleton_iff.mp
    (congrArg Units.val eq))
  exact ⟨i.symm ≪≫ l ≪≫ j⟩

/-- An autoequivalence preserving a fixed central comparison is trivial
up to an isomorphism of bimodule functors. -/
theorem translation_equivalence_trivial
    {T : BimoduleCategoryEquivalence C D M.carrier M.carrier}
    (hT : a.PreservedBy a T.functor) :
    Nonempty (T.functor ≅ BimoduleFunctor.id C D M.carrier) :=
  h.translation_equivalence_unique (U := .refl C D M.carrier) hT a.preservedBy_id

end CatLib.FiniteSemisimpleBimoduleCategory.HasInverse
