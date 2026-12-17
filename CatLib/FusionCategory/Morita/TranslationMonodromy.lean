/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:26:46 +08:00
-/
module

public import CatLib.TensorCategory.Module.CompatibleTranslations
public import CatLib.FusionCategory.Morita.BimoduleAutomorphisms
public import CatLib.FusionCategory.Center.IdentityAutCenter

/-!
# Monodromy computes the change of central comparisons

Under translation by `W ∈ Z(C)`, a comparison `Z · m ≅ m · F(Z)` changes by
the two crossings of `W` and `Z`. For invertible `W` this is precisely the
tensor automorphism of the identity associated with `[W]` by monodromy.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §5.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  FiniteSemisimpleBimoduleCategory.linearModule

variable {C : Type*} [Category* C]

/-- Sliding two central objects around one another on a module is the
action of the composite of their two half-braidings. -/
theorem centralActionIso_monodromy [MonoidalCategory C] {M : Type*} [Category* M]
    [MonoidalLeftAction C M] (W Z : Center C) (m : M) {f : Z.1 ⟶ Z.1}
    (eq : W.1 ◁ f = (W.2.β Z.1).hom ≫ (Z.2.β W.1).hom) :
    (centralActionIso W Z.1 m).hom ≫ (centralActionIso Z W.1 m).hom =
      W.1 ⊴ₗ (f ⊵ₗ m) := by
  have w := congrArg (fun g => g ⊵ₗ m) eq
  rw [whiskerLeft_actionHomLeft, comp_actionHomLeft] at w
  change ((_ ≫ (W.2.β Z.1).hom ⊵ₗ m ≫ (αₗ Z.1 W.1 m).hom) ≫
      (αₗ Z.1 W.1 m).inv ≫ (Z.2.β W.1).hom ⊵ₗ m ≫ _) = _
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc
    ((W.2.β Z.1).hom ⊵ₗ m), ← w]
  simp only [Category.assoc, Iso.symm_hom, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

namespace FiniteSemisimpleBimoduleCategory
variable {k : Type*} [Field k] {D : Type*} [Category* D] [FusionCategory k C] [FusionCategory k D]
    (M : FiniteSemisimpleBimoduleCategory k C D)
    {F : Center C ⥤ Center Dᴹᵒᵖ} [F.Monoidal] (a b : CentralTranslationComparison M.carrier F)

/-- Compute the comparison square for translation by any central object. -/
theorem centralEndofunctor_preserves_iff (W : Center C) :
    a.PreservedBy b (M.centralEndofunctor.obj W).unmop ↔ ∀ Z m, W.1 ⊴ₗ (a.iso Z m).hom =
      (centralActionIso W Z.1 m).hom ≫ (centralActionIso Z W.1 m).hom ≫
        W.1 ⊴ₗ (b.iso Z m).hom := by
  unfold CentralTranslationComparison.PreservedBy
  apply forall_congr'
  intro Z
  apply forall_congr'
  intro m
  change (centralActionIso W Z.1 m).inv ≫ W.1 ⊴ₗ (a.iso Z m).hom =
    (b.iso Z (W.1 ⊙ₗ m)).hom ≫
      δₗ (MonoidalRightAction.actionRight M.carrier (F.obj Z).1.unmop) W.1 m ↔ _
  rw [Iso.inv_comp_eq, b.left, Category.assoc, Category.assoc, μₗ_comp_δₗ]
  erw [Category.comp_id]

/-- The correction on the source comparison is the automorphism of `Z` given
by the monodromy of the translating object `W`. -/
theorem centralEndofunctor_preserves_iff_monodromy [IsAlgClosed k] [CharZero k] {W : Center C}
    (w : IsTensorInvertible W) :
    a.PreservedBy b (M.centralEndofunctor.obj W).unmop ↔ ∀ Z m, (a.iso Z m).hom =
      ((FusionCenter.centerMonodromyEquiv k C ((isTensorInvertible_iff_isUnit W).mp w).unit).app Z).f
        ⊵ₗ m ≫ (b.iso Z m).hom := by
  obtain ⟨e, he⟩ := M.centralEndofunctor_equivalence w
  have fa : (actionLeft M.carrier W.1).Faithful := by
    change (M.centralEndofunctor.obj W).unmop.toFunctor.Faithful
    rw [← he]
    exact inferInstanceAs e.toEquivalence.functor.Faithful
  rw [M.centralEndofunctor_preserves_iff]
  apply forall_congr'
  intro Z
  apply forall_congr'
  intro m
  rw [← Category.assoc, centralActionIso_monodromy W Z m (FusionCenter.centerMonodromyEquiv_spec k w Z),
    ← actionHomRight_comp]
  exact ⟨fun h => (actionLeft M.carrier W.1).map_injective h, fun h => congrArg (W.1 ⊴ₗ ·) h⟩

end FiniteSemisimpleBimoduleCategory
end CatLib
