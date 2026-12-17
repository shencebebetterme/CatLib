/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:30:14 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedLeftAction

/-! # The left unit for the relative Deligne product

The action `C × M ⥤ M` represents balanced bifunctors with a regular
first variable. Evaluation at `𝟙_ C` gives the inverse functor. The
comparison uses the balancing to move the entire first variable to
the second. This also gives the right-exact linear universal property.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k]
variable {C M E : Type*} [Category* C] [MonoidalCategory C] [Category* M]
    [MonoidalLeftAction C M] [Category* E]

namespace BalancedBifunctor

/-- Evaluate the first argument at the tensor unit. -/
abbrev atLeftUnit (B : BalancedBifunctor C C M E) : M ⥤ E :=
  Prod.sectR (𝟙_ C) M ⋙ B.toFunctor

variable (B : BalancedBifunctor C C M E)

/-- Move `X` across the balancing, after inserting the unit on the left. -/
def leftRegularComparisonApp (X : C) (m : M) :
    B.toFunctor.obj (X,m) ≅ B.toFunctor.obj (𝟙_ C,X ⊙ₗ m) :=
  B.toFunctor.mapIso ((λ_ X).symm.prod (Iso.refl m)) ≪≫ B.balance (𝟙_ C) X m

@[reassoc] theorem leftRegularComparison_naturality
    {X Y : C} {m n : M} (f : X ⟶ Y) (g : m ⟶ n) :
    B.toFunctor.map (f ×ₘ g) ≫ (B.leftRegularComparisonApp Y n).hom =
      (B.leftRegularComparisonApp X m).hom ≫ B.toFunctor.map (𝟙 _ ×ₘ (f ⊙ₗₘ g)) := by
  dsimp only [leftRegularComparisonApp, Iso.trans_hom, Functor.mapIso_hom]
  rw [Category.assoc, ← B.naturality (𝟙 _) f g, ← Category.assoc, ← Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  apply CategoryTheory.Prod.hom_ext
  · change f ≫ (λ_ Y).inv = (λ_ X).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ f)
    simp
  · simp

theorem leftRegularComparison_balanced (X Y : C) (m : M) :
    (B.balance X Y m).hom ≫ (B.leftRegularComparisonApp X (Y ⊙ₗ m)).hom =
      (B.leftRegularComparisonApp (X ⊗ Y) m).hom ≫
        B.toFunctor.map (𝟙 _ ×ₘ (αₗ X Y m).hom) := by
  let F := B.toFunctor
  change (B.balance X Y m).hom ≫ F.map ((λ_ X).inv ×ₘ 𝟙 _) ≫
      (B.balance (𝟙_ C) X (Y ⊙ₗ m)).hom =
    (F.map ((λ_ (X ⊗ Y)).inv ×ₘ 𝟙 _) ≫ (B.balance (𝟙_ C) (X ⊗ Y) m).hom) ≫
      F.map (𝟙 _ ×ₘ (αₗ X Y m).hom)
  have nat := B.naturality (λ_ X).inv (𝟙 Y) (𝟙 m)
  simp only [id_actionHom, actionHomRight_id] at nat
  rw [← reassoc_of% nat, Category.assoc, ← B.associativity (𝟙_ C) X Y m]
  conv_rhs => rw [← Category.assoc, ← F.map_comp]
  congr 2
  apply CategoryTheory.Prod.hom_ext
  · change ((λ_ X).inv ⊗ₘ 𝟙 Y) = (λ_ (X ⊗ Y)).inv ≫ (α_ (𝟙_ C) X Y).inv
    simp
  · simp

/-- The extension along the left action is inverse to restriction,
including compatibility with the balancing. -/
def leftRegularComparison :
    B ≅ (leftAction C M).postcompose B.atLeftUnit := by
  let e : B.toFunctor ≅ ((leftAction C M).postcompose B.atLeftUnit).toFunctor :=
    NatIso.ofComponents (fun p => B.leftRegularComparisonApp p.1 p.2)
      (fun f => B.leftRegularComparison_naturality f.1 f.2)
  exact isoMk e B.leftRegularComparison_balanced

variable (C M E)

/-- Evaluation at the left unit exhibits the balanced universal property. -/
def leftRegularEquivalence : (M ⥤ E) ≌ BalancedBifunctor C C M E := by
  let R := (leftAction C M).restrict E
  let U : BalancedBifunctor C C M E ⥤ (M ⥤ E) := {
    obj B := B.atLeftUnit
    map f := Functor.whiskerLeft (Prod.sectR (𝟙_ C) M) f.hom }
  let unit (F : M ⥤ E) : (R ⋙ U).obj F ≅ F := NatIso.ofComponents
    (fun m => F.mapIso (λₗ[C] m)) (by
      intro m n f
      change F.map (𝟙 _ ⊙ₗₘ f) ≫ F.map _ = F.map _ ≫ F.map f
      rw [id_actionHom, ← F.map_comp, ← F.map_comp]
      exact congrArg F.map (actionUnitIso_hom_naturality (C := C) f).symm)
  refine CategoryTheory.Equivalence.mk R U
    (NatIso.ofComponents (F := R ⋙ U) (G := 𝟭 _) unit ?_).symm
    (NatIso.ofComponents (F := 𝟭 _) (G := U ⋙ R) leftRegularComparison ?_).symm
  · intro F G f
    ext m
    exact (f.naturality (λₗ[C] m).hom).symm
  · intro B D f
    apply Hom.ext
    ext p
    change f.hom.app p ≫ D.toFunctor.map ((λ_ p.1).inv ×ₘ 𝟙 _) ≫
        (D.balance (𝟙_ C) p.1 p.2).hom =
      (B.toFunctor.map ((λ_ p.1).inv ×ₘ 𝟙 _) ≫ (B.balance (𝟙_ C) p.1 p.2).hom) ≫
        f.hom.app (𝟙_ C,p.1 ⊙ₗ p.2)
    rw [← Category.assoc, ← f.hom.naturality, Category.assoc, Category.assoc, f.comm]
    rfl

end BalancedBifunctor

namespace RelativeDeligneTensorProduct
variable (C M) [Abelian C] [Abelian M] [Linear k C] [Linear k M]

/-- For a right-exact bilinear left action the category `M` realizes
the product `C ⊠_C M`. -/
def regularLeft (h : rightExactBilinear k C M M (BalancedBifunctor.leftAction C M).toFunctor) :
    RelativeDeligneTensorProduct (C := C) (M := C) (N := M) (P := M) k where
  tensor := ⟨BalancedBifunctor.leftAction C M, h⟩
  universal E _ _ _ := by
    let e := BalancedBifunctor.leftRegularEquivalence C M E
    refine {faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩}
    · intro F G a b eq
      apply ObjectProperty.hom_ext
      apply e.functor.map_injective
      exact congrArg ((rightExactBalanced C C M E k).ι.map) eq
    · intro F G a
      obtain ⟨b,eq⟩ := e.functor.map_surjective a.hom
      exact ⟨ObjectProperty.homMk b, ObjectProperty.hom_ext _ eq⟩
    · intro B
      let T : RightExactLinearFunctor k M E := ⟨B.obj.atLeftUnit, B.property.2 (𝟙_ C)⟩
      exact ⟨T, ⟨ObjectProperty.isoMk _ B.obj.leftRegularComparison.symm⟩⟩

end RelativeDeligneTensorProduct
end CatLib
