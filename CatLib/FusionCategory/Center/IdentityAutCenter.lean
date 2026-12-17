/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:10:54 +08:00
-/
module

public import CatLib.FusionCategory.Center.IdentityAutTransport
public import CatLib.FusionCategory.Center.MugerNondegenerate

/-! # Invertible central objects as obstruction coefficients

The Drinfeld center of a fusion category in characteristic zero is
nondegenerate. Specializing the natural monodromy isomorphism therefore
identifies `Inv(Z(C))` with `Aut⊗(𝟭 Z(C))` without any choice of braiding
or pivotal structure on `C`. See Etingof, Nikshych and Ostrik,
*Fusion categories and homotopy theory*, §§5–6.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.FusionCenter
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category* C] [FusionCategory k C]

/-- The two descriptions `Inv(Z(C))` and `Aut⊗(𝟭 Z(C))` of the first
obstruction coefficient group are naturally isomorphic. -/
def centerMonodromyEquiv : (Skeleton (Center C))ˣ ≃* TensorIdentityAut (Center C) := by
  letI := FusionCategory.center k C
  letI := BraidedFusionCategory.ofExisting k (Center C)
  exact TensorIdentityAut.monodromyEquiv k (isMugerNondegenerate_center k)

variable {C}

/-- For a central invertible `X`, the component at `Y` is obtained by
cancelling `X` from the composite of their two half-braidings. -/
theorem centerMonodromyEquiv_spec {X : Center C} (hx : IsTensorInvertible X) (Y : Center C) :
    X.1 ◁ ((centerMonodromyEquiv k C ((isTensorInvertible_iff_isUnit X).mp hx).unit).app Y).f =
      (X.2.β Y.1).hom ≫ (Y.2.β X.1).hom := by
  let := FusionCategory.center k C
  let := BraidedFusionCategory.ofExisting k (Center C)
  exact congrArg Center.Hom.f (TensorIdentityAut.monodromyEquiv_spec k
    (isMugerNondegenerate_center k) hx Y)

/-- The coefficient isomorphism respects every braided equivalence of
centers, including braided autoequivalences coming from Morita symmetries. -/
theorem centerMonodromyEquiv_natural {D : Type*} [Category* D] [FusionCategory k D]
    (e : Center C ≌ Center D) [e.functor.Braided] (u : (Skeleton (Center C))ˣ) :
    TensorIdentityAut.transportEquiv e (centerMonodromyEquiv k C u) =
      centerMonodromyEquiv k D (Units.mapEquiv (Skeleton.mulEquiv e) u) :=
  TensorIdentityAut.monodromyHom_natural e u

end CatLib.FusionCenter
