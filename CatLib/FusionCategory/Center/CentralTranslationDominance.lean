/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 09:03:53 +08:00
-/
module

public import CatLib.FusionCategory.Center.DominantMorita
public import CatLib.FusionCategory.Center.CanonicalAlgebra

/-! # Central translations generate the dual category

For an indecomposable finite semisimple module category, each equivariant
endofunctor is a retract of a central translation `m ↦ Z ⊙ m`. This follows
from double duality and the split counit of central induction for the dual.
See EGNO, *Tensor Categories*, §§7.13 and 8.12.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
set_option backward.isDefEq.respectTransparency false
universe u v w
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [FusionCategory k C]
  {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [LinearModuleCategory C M k] [FiniteAbelianCategory k M] [Nonempty (SimpleClass M)]
  (ss : ∀ m : M, IsFiniteSemisimple m) (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
local notation "D" => DualModuleCategory C M k
local instance (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2

include ss irr in
/-- Every module endofunctor is a direct summand of some `m ↦ Z ⊙ m`, with both
splitting arrows equivariant. -/
theorem exists_retract_centralTranslation (P : D) :
    ∃ Z : Center C, Nonempty (Retract P (centralActionObj k Z)) := by
  let := fusion (C := C) k ss irr
  let := (fusion (C := C) k ss irr).rigid
  let (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let s : SimpleClass M := Classical.choice inferInstance
  let : (doubleDualAction k C M).IsEquivalence := doubleDualIsEquivalence k ss s.rep (Simple.not_isZero _)
  let J := centerAction C M k
  let : J.IsEquivalence := centerActionIsEquivalenceOfDoubleDual k C M
  let I := FusionCategory.centralInduction k D
  let a := FusionCategory.centralInductionAdjunction k D
  let p := a.counit.app P
  let splitting : Retract P ((Center.forget D).obj (I.obj P)) := ⟨section_ p, p, IsSplitEpi.id p⟩
  let e := (Center.forget D).mapIso (J.objObjPreimageIso (I.obj P))
  exact ⟨J.objPreimage (I.obj P), ⟨splitting.trans (Retract.ofIso e.symm)⟩⟩

include ss irr in
/-- A functor into the dual is dominant if its image contains each central
translation up to equivariant isomorphism. -/
theorem dominant_of_centralTranslations {T : Type*} [Category* T] (F : T ⥤ D)
    (h : ∀ Z : Center C, ∃ t : T, Nonempty (centralActionObj k Z ≅ F.obj t)) : IsDominant F := by
  intro P
  obtain ⟨Z, ⟨r⟩⟩ := exists_retract_centralTranslation k ss irr P
  obtain ⟨t, ⟨e⟩⟩ := h Z
  exact ⟨t, P, r.i ≫ e.hom, 𝟙 P, inferInstance, inferInstance⟩

end CatLib.DualModuleCategory
