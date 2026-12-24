/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.BoundedComparison
public import CatLib.TensorCategory.Equivariantization.Pretriangulated
public import CatLib.CategoryTheory.DerivedDivision

/-! # The comparison commutes with the pointwise shift

The canonical shift on `Dᵇ(C)ᴳ` sends an equivariant object to its
shift with the equivariance transported through each action functor.
We lift the shift isomorphism of the derived forgetful functor through
the equivariant category and check its zero and addition laws.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject

open CategoryTheory Category Limits CategoricalGroupAction DerivedCategory Pretriangulated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
attribute [local instance] boundedAction EquivariantObject.hasShift forgetCommShift

universe w w'
variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
    [Abelian C] [HasDerivedCategory.{w} C]

instance boundedActCommShift (g : G) : (act (Bounded C) g).CommShift ℤ :=
  (inferInstance : (BoundedDerived.map (act C g)).CommShift ℤ)

instance boundedActTriangulated (g : G) : (act (Bounded C) g).IsTriangulated :=
  (inferInstance : (BoundedDerived.map (act C g)).IsTriangulated)

instance boundedMulCommShift (g h : G) : NatTrans.CommShift (mulIso (Bounded C) g h).hom ℤ :=
  BoundedDerived.comp_commShift (productIso C g h rfl)

variable (G C) [HasDerivedCategory.{w'} (EquivariantObject G C)]

/-- On underlying objects the comparison with a shift is exactly the
one for `Dᵇ(U)`. It is equivariant by compatibility of the natural
isomorphisms `U ⋙ T g ≅ U` with derived shifts. -/
def boundedShiftIso (n : ℤ) :
    shiftFunctor (Bounded (EquivariantObject G C)) n ⋙ boundedEquivariantComparison G C ≅
      boundedEquivariantComparison G C ⋙ shiftFunctor (EquivariantObject G (Bounded C)) n :=
  NatIso.ofComponents (fun X => isoMk
    (((BoundedDerived.map (forget G C)).commShiftIso n).app X) (fun g => by
      have h := (BoundedDerived.comp (forgetActionIso G C g)).hom.shift_app_comm n X
      rw [CategoryTheory.Functor.commShiftIso_comp_hom_app, assoc] at h
      exact h.symm)) (fun f => Hom.ext
        (((BoundedDerived.map (forget G C)).commShiftIso n).hom.naturality f))

/-- The comparison functor commutes coherently with the canonical shift
on equivariant objects. -/
instance boundedComparisonCommShift : (boundedEquivariantComparison G C).CommShift ℤ where
  commShiftIso := boundedShiftIso G C
  commShiftIso_zero := by
    ext X
    apply Hom.ext
    rw [CategoryTheory.Functor.CommShift.isoZero_hom_app]
    have e := congr(($((BoundedDerived.map (forget G C)).commShiftIso_zero ℤ)).hom.app X)
    rw [CategoryTheory.Functor.CommShift.isoZero_hom_app] at e
    exact e
  commShiftIso_add n m := by
    ext X
    apply Hom.ext
    rw [CategoryTheory.Functor.CommShift.isoAdd_hom_app]
    have e := congr(($((BoundedDerived.map (forget G C)).commShiftIso_add n m)).hom.app X)
    rw [CategoryTheory.Functor.CommShift.isoAdd_hom_app] at e
    exact e

variable [Fintype G] (div : ∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => Fintype.card G • f))

/-- With the canonical pretriangulation of the equivariant derived category,
the comparison preserves distinguished triangles. -/
theorem boundedComparison_exact :
    letI := pretriangulated G (Bounded C) (bounded_bijective_nsmul _ div)
    (boundedEquivariantComparison G C).IsTriangulated := by
  let := pretriangulated G (Bounded C) (bounded_bijective_nsmul _ div)
  refine ⟨fun S hS => ?_⟩
  let U := BoundedDerived.map (forget G C)
  change Triangle.mk (U.map S.mor₁) (U.map S.mor₂)
    ((U.map S.mor₃ ≫ (U.commShiftIso (1 : ℤ)).hom.app S.obj₁) ≫ 𝟙 _) ∈ distTriang (Bounded C)
  rw [comp_id]
  exact U.map_distinguished S hS

end CatLib.EquivariantObject
