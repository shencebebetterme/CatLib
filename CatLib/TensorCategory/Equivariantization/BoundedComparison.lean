/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:41:11 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.BoundedAction
public import CatLib.TensorCategory.Equivariantization.FreeOrbit
public import CatLib.TensorCategory.Equivariantization.Finiteness

/-! # Comparing equivariance before and after bounded derivation

The forgetful functor `U` carries isomorphisms `U ⋙ T g ≅ U`.
Deriving them gives equivariance on `Dᵇ(U)` and hence the comparison
functor of Chen, Proposition 4.5.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject

open CategoryTheory Category Limits CategoricalGroupAction DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] boundedAction

universe w w'
variable (G C : Type*) [Group G] [Category* C] [CategoricalGroupAction G C]

/-- The equivariant structures give the natural invariance
`U ⋙ T g ≅ U` of the forgetful functor. -/
def forgetActionIso (g : G) : forget G C ⋙ act C g ≅ forget G C :=
  NatIso.ofComponents (fun X => X.u g) (fun f => (f.comm g).symm)

variable [Abelian C] [HasDerivedCategory.{w} C]
  [HasDerivedCategory.{w'} (EquivariantObject G C)]

/-- The action on the underlying derived object comes from the
componentwise action `T g Xⁿ ≅ Xⁿ`. -/
def boundedEquivariant (X : Bounded (EquivariantObject G C)) : EquivariantObject G (Bounded C) where
  obj := (BoundedDerived.map (forget G C)).obj X
  u g := (BoundedDerived.comp (forgetActionIso G C g)).app X
  mul g h := by
    apply ObjectProperty.hom_ext
    exact DerivedCoherence.assoc (forgetActionIso G C h) (productIso C g h rfl)
      (forgetActionIso G C g) (forgetActionIso G C (g * h)) (fun Y => by
        simpa only [forgetActionIso, NatIso.ofComponents_hom_app, productIso_app, eqToHom_refl,
          comp_id, forget_obj] using! Y.mul g h) X.obj

/-- Chen's comparison `Dᵇ(Cᴳ) ⥤ Dᵇ(C)ᴳ`, defined for every group action
before imposing finiteness or invertibility of the group order. -/
def boundedEquivariantComparison :
    Bounded (EquivariantObject G C) ⥤ EquivariantObject G (Bounded C) where
  obj := boundedEquivariant G C
  map f := ⟨(BoundedDerived.map (forget G C)).map f, fun g =>
    ((BoundedDerived.comp (forgetActionIso G C g)).hom.naturality f).symm⟩
  map_id X := Hom.ext ((BoundedDerived.map (forget G C)).map_id X)
  map_comp f g := Hom.ext ((BoundedDerived.map (forget G C)).map_comp f g)

instance : (boundedEquivariantComparison G C).Additive where
  map_add := by
    intro X Y f g
    exact Hom.ext ((BoundedDerived.map (forget G C)).map_add (f := f) (g := g))

variable [Finite G]

local instance boundedInductionIsLeftAdjoint : (induction G C).IsLeftAdjoint := (inductionAdjunction G C).isLeftAdjoint
local instance boundedInductionIsRightAdjoint : (induction G C).IsRightAdjoint := (coinductionAdjunction G C).isRightAdjoint

/-- The comparison followed by forgetting is `Dᵇ(U)`, right adjoint
to the derived orbit sum. -/
def boundedInductionAdjunction :
    BoundedDerived.map (induction G C) ⊣ boundedEquivariantComparison G C ⋙ forget G (Bounded C) :=
  BoundedDerived.adjunction (inductionAdjunction G C)

/-- The cocone of all translates of the derived adjunction unit
`X ⟶ Dᵇ(U) Dᵇ(Ind) X`. -/
def boundedOrbitCofan (X : Bounded C) : Cofan (fun g : G => (act (Bounded C) g).obj X) :=
  orbitCofan (V := (boundedEquivariantComparison G C).obj
    ((BoundedDerived.map (induction G C)).obj X)) ((boundedInductionAdjunction G C).unit.app X)

end CatLib.EquivariantObject
