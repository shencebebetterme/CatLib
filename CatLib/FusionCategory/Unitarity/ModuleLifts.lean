/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:38:42 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.ModuleModel
public import CatLib.FusionCategory.Unitarity.ModuleFunctorCategory

/-! # Lifting functors and equivalences to unitary presentations

No compatibility with a dagger is requested on the input functor. Two
lifts are unitarily isomorphic exactly when the corresponding original
functors are isomorphic. Polar decomposition makes the unitary factor
of each fixed comparison unique.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Modules.Presentation
open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCategory CStarCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000

universe u u' v
variable {C M N : Type*} [Category.{v} C] [Category* M] [Category* N] [UFC C]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    (P : Presentation.{u} C M) (Q : Presentation.{u'} C N)

local notation "U" => ObjectProperty.FullSubcategory (unitaryFunctor C P.model Q.model)

/-- The comparison first forgets the daggers, then conjugates by the
two presenting equivalences. -/
def functors : U ≌ ModuleFunctor C M N := by
  let := AdmitsFusion.ofExisting ℂ C
  let := IsUnitaryFusion.ofExisting C
  let := P.unitary
  let := Q.unitary
  exact Modules.comparison P.comparison Q.comparison

instance : (P.functors P).functor.Monoidal := by
  let := AdmitsFusion.ofExisting ℂ C
  let := IsUnitaryFusion.ofExisting C
  let := P.unitary
  exact inferInstanceAs (Modules.comparison P.comparison P.comparison).functor.Monoidal

instance [Abelian N] [∀ X : C, (actionLeft N X).Additive] :
    (P.functors Q).functor.Additive := by
  let : Q.comparison.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  exact inferInstanceAs ((unitaryFunctor C P.model Q.model).ι ⋙
    (ModuleFunctor.congr P.comparison Q.comparison).functor).Additive

instance [Abelian N] [Linear ℂ N] [LinearModuleCategory C N ℂ] :
    (P.functors Q).functor.Linear ℂ :=
  inferInstanceAs (((unitaryFunctor C P.model Q.model).ι ⋙
    (ModuleFunctor.congr P.comparison Q.comparison).functor).Linear ℂ)

local notation "H" => CategoryTheory.Equivalence.functor (functors P Q)

/-- All isomorphisms between functors on the original categories
lift uniquely after requiring the error relative to the unitary lift
to be positive on each object. -/
theorem comparison_phase {F G : U} (i : (H).obj F ≅ (H).obj G) :
    ∃! a : F ≅ G, IsUnitaryIso a ∧
      ∀ m : P.model, Positive (((H).preimage i.hom).hom.hom.app m ≫ a.inv.hom.hom.app m) :=
  existsUnique_unitary_factor ((H).preimageIso i)

theorem isomorphic_iff (F G : U) :
    Nonempty ((H).obj F ≅ (H).obj G) ↔ ∃ i : F ≅ G, IsUnitaryIso i := by
  constructor
  · rintro ⟨i⟩
    obtain ⟨a, ⟨h,_⟩, _⟩ := P.comparison_phase Q i
    exact ⟨a,h⟩
  · rintro ⟨i,_⟩
    exact ⟨(H).mapIso i⟩

/-- Lifting reflects and preserves categorical equivalence. -/
theorem isEquivalence_iff (F : U) :
    ((H).obj F).toFunctor.IsEquivalence ↔ F.obj.toFunctor.IsEquivalence := by
  let A := P.comparison.inverse.toFunctor
  let B := Q.comparison.toFunctor
  let T := F.obj.toFunctor
  change ((A ⋙ T) ⋙ B).IsEquivalence ↔ T.IsEquivalence
  constructor
  · intro h
    let := Functor.isEquivalence_of_comp_right (A ⋙ T) B
    exact Functor.isEquivalence_of_comp_left A T
  · intro h
    infer_instance

/-- Every equivalence between the original modules has a unitary lift. -/
theorem lift_equivalence (E : ModuleEquivalence C M N) :
    ∃ F : U, F.obj.toFunctor.IsEquivalence ∧ Nonempty ((H).obj F ≅ E.toModuleFunctor) := by
  let F := (P.functors Q).inverse.obj E.toModuleFunctor
  let i := (P.functors Q).counitIso.app E.toModuleFunctor
  exact ⟨F, (P.isEquivalence_iff Q F).mp
    (Functor.isEquivalence_of_iso (F := E.toFunctor) (ModuleFunctor.forget.mapIso i.symm)), ⟨i⟩⟩

end CatLib.Unitary.Modules.Presentation
