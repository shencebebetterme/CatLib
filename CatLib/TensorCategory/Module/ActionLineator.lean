/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:12:19 +08:00
-/
module

public import CatLib.CategoryTheory.MonoidalDual
public import CatLib.TensorCategory.Module.RestrictAction

/-! # Equivariant identities from monoidal comparisons

A monoidal comparison between two actions on one category gives a
lineator on its identity functor. Composition changes either endpoint of
a module functor. This construction also works for non-rigid acting categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Functor.LeftLinear
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096

namespace IdentityLineator
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M]
    (s t : MonoidalLeftAction C M)

/-- An intertwining natural transformation, evaluated at each object. -/
@[instance_reducible] def ofMonoidalLax
    (a : @curriedActionMop C M _ _ _ t ⟶ @curriedActionMop C M _ _ _ s) [a.IsMonoidal] :
    @Functor.LaxLeftLinear M M _ _ (𝟭 M) C _ _ s t :=
  @Functor.LaxLeftLinear.mk M M _ _ (𝟭 M) C _ _ s t
    (fun X m => (a.app X).unmop.app m)
    (fun {_ _} f m => congrArg (fun b => b.unmop.app m) (a.naturality f))
    (fun X {_ _} f => (a.app X).unmop.naturality f)
    (fun X Y m => by
      have h := NatTrans.IsMonoidal.app_tensor_comp_δ a X Y
      rw [MonoidalCategory.tensorHom_def'] at h
      exact congrArg (fun b => b.unmop.app m) h)
    (fun m => (congrArg (fun b => b.unmop.app m) (NatTrans.IsMonoidal.app_unit_comp_η a)).symm)

/-- The components of a monoidal isomorphism define a strong lineator. -/
@[instance_reducible] def ofMonoidal
    (i : @curriedActionMop C M _ _ _ t ≅ @curriedActionMop C M _ _ _ s) [i.hom.IsMonoidal] :
    @Functor.LeftLinear M M _ _ (𝟭 M) C _ _ s t :=
  @ModuleInternalHom.leftLinearOfIsIso C M _ _ _ s M _ t (𝟭 M) (ofMonoidalLax s t i.hom)
    (fun X m => inferInstanceAs (IsIso (((i.app X).unmop.app m).hom)))

/-- Transporting the monoidal structure of an action along an isomorphism
of functors gives the identity an equivariant structure. -/
@[instance_reducible] def ofTransport
    {T : C ⥤ (M ⥤ M)ᴹᵒᵖ} (i : @curriedActionMop C M _ _ _ t ≅ T) :
    letI := Functor.Monoidal.transport i
    @Functor.LeftLinear M M _ _ (𝟭 M) C _ _ (actionOfMonoidalFunctorToEndofunctorMop T) t := by
  let := Functor.Monoidal.transport i
  exact @ofMonoidal C M _ _ _ (actionOfMonoidalFunctorToEndofunctorMop T) t i
    (Functor.Monoidal.natTransIsMonoidal_of_transport i)

end IdentityLineator
namespace RestrictAction

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (i : F ≅ G) [i.hom.IsMonoidal]
    (M : Type*) [Category* M] [MonoidalLeftAction D M]

/-- An isomorphism of tensor functors identifies their restricted actions. -/
def congr : @ModuleFunctor C _ _ M M _ _ (action G M) (action F M) := by
  let j := Functor.isoWhiskerRight i (curriedActionMop D M)
  have k : j.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight i.hom (curriedActionMop D M)))
  exact @ModuleFunctor.mk C _ _ M M _ _ (action G M) (action F M) (𝟭 M)
    (@IdentityLineator.ofMonoidal C M _ _ _ (action G M) (action F M) j k)

variable {M} {N : Type*} [Category* N] [MonoidalLeftAction C N]

/-- Change the tensor functor along which the source action is restricted. -/
def changeSource (H : letI := action F M; ModuleFunctor C M N) :
    letI := action G M; ModuleFunctor C M N :=
  @ModuleFunctor.comp C _ _ M M _ _ (action G M) (action F M) N _ _ (congr i M) H

end RestrictAction
end CatLib
