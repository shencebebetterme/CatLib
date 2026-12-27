/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:19:16 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Trace

/-! # Compatibility of the character with the tensor action -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section
variable {k : Type*} [Field k] {C M : Type*} [Category* C] [Category* M]
    [FiniteMultitensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

variable [FiniteAbelianCategory k M]

open MonoidalOpposite
attribute [local instance] endofunctorMonoidalCategory

def evaluation (k : Type*) [Field k] (C M : Type*) [Category* C] [Category* M]
    [FiniteMultitensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M] :
    actionLeft M (adjoint k C M).1 ⟶ 𝟭 M :=
  ((adj k C M).counit.app (identity k C M)).hom

theorem raw_evaluation :
    ((rawAdj k C M).counit.app (mop (𝟭 M))).unmop = evaluation k C M := by
  let := raw_leftAdjoint k C M
  let a := Adjunction.ofIsLeftAdjoint (curriedAction C M)
  have e := a.map_restrictFullyFaithful_counit_app
    (Functor.FullyFaithful.id C) (rightExactLinear k M M).fullyFaithfulι
    (L := action k C M) (R := right k C M) (Iso.refl _) (Iso.refl _) (identity k C M)
  change ((a.comp (unmopEquiv _).symm.toAdjunction).counit.app _).unmop = _
  rw [Adjunction.comp_counit_app]
  change a.counit.app (𝟭 M) ≫ 𝟙 _ = _
  simp only [Iso.refl_inv, NatTrans.id_app] at e
  erw [(curriedAction C M).map_id, id_comp, id_comp] at e
  rw [comp_id]
  exact e.symm

/-- The half-braiding of the end makes universal evaluation equivariant. -/
theorem evaluation_tensor (X : C) (m : M) :
    (evaluation k C M).app (X ⊙ₗ m) = (centralActionIso (adjoint k C M) X m).hom ≫
      X ⊴ₗ (evaluation k C M).app m := by
  let P := (crossings k C M).obj (𝟙_ _)
  let u := (RelativeCenter.liftRight (rawAdj k C M)).2.counit.app P
  have hu : u.f.unmop = evaluation k C M :=
    (congrArg Quiver.Hom.unmop (RelativeCenter.liftRight_counit (rawAdj k C M) P)).trans
      raw_evaluation
  have e := congrArg (fun f => f.unmop.app m) (u.comm X)
  change u.f.unmop.app (X ⊙ₗ m) ≫ 𝟙 _ =
    (centralActionIso (adjoint k C M) X m).hom ≫ X ⊴ₗ u.f.unmop.app m at e
  erw [hu, comp_id] at e
  exact e

end

variable {k : Type*} [Field k] {C M : Type*} [Category* C] [Category* M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

variable [FiniteAbelianCategory k M]
open FusionCenter MonoidalOpposite
attribute [local instance] endofunctorMonoidalCategory

namespace InternalTrace
variable (t : InternalTrace k C M) (p : PivotalStructure C)

/-- Partial trace compatibility in generalized elements, with an arbitrary
parameter crossing and arbitrary internal endomorphism. -/
def Compatible : Prop :=
  ∀ (X T U : C) (m : M) (b : T ⊗ X ⟶ X ⊗ U) (g : U ⊙ₗ m ⟶ m),
    t.tr (X ⊙ₗ m) T ((αₗ T X m).inv ≫ b ⊵ₗ m ≫ (αₗ X U m).hom ≫ X ⊴ₗ g) =
      closeStrand (η_ X (Xᘁ)) (pivotalCap p X) (b ≫ X ◁ t.tr m U g ≫ (ρ_ X).hom)

theorem character_transfer (hp : t.Compatible p) (X : C) (m : M) :
    t.character (X ⊙ₗ m) = transfer p X (adjoint k C M) (t.character m) := by
  let Z := adjoint k C M
  change t.tr _ Z.1 ((evaluation k C M).app _) = _
  rw [evaluation_tensor]
  simp only [centralActionIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, assoc]
  exact hp X Z.1 Z.1 m (Z.2.β X).hom ((evaluation k C M).app m)

variable {I : C ⥤ Center C} (a : Center.forget C ⊣ I)

/-- Lemma 5.9. -/
theorem character_tensor (hp : t.Compatible p) (X : C) (m : M) :
    t.character (X ⊙ₗ m) = star k a (adjoint k C M) (internalCharacter k a p X)
      (t.character m) := by
  let Z := adjoint k C M
  let f := phi k a Z (t.character m)
  have e : f.f ≫ a.counit.app _ = t.character m := (a.homEquiv Z _).symm_apply_apply _
  rw [character_transfer t p hp]
  have h := transfer_precomp p X f (a.counit.app _)
  rw [e] at h
  exact h.trans (assoc _ _ _)

end InternalTrace

end CatLib.ActionEnd
