/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:01:54 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.LocalBraiding
public import CatLib.TensorCategory.Deequivariantization.Twist

/-! # Braiding a twisted-local module past another module

For a commutative algebra acted on by a group, the degree-`g` variant of
locality compares monodromy with twisting the algebra argument by `g⁻¹`.
The ambient braiding then induces a map from `M ⊗_A N` to `T_g(N) ⊗_A M`.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory MonoidalCategory BraidedCategory Limits RightModules
set_option backward.isDefEq.respectTransparency false
variable {C G : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [Group G]
    (A : Mon C) (ρ : G →* End A)

/-- Monodromy on a module of degree `g` acts on its algebra argument by `g⁻¹`.
The inverse matches the restriction-of-scalars convention for `twist`. -/
def IsTwistedLocal (g : G) (M : RightModules A.X) : Prop :=
  (doubleBraiding M.A A.X).hom ≫ M.a = M.A ◁ actHom A ρ g⁻¹ ≫ M.a

@[simp] theorem isTwistedLocal_one (M : RightModules A.X) :
    IsTwistedLocal A ρ 1 M ↔ IsLocalModule A.X M := by
  simp [IsTwistedLocal, IsLocalModule]

variable (g : G) (M N : RightModules A.X) {T : C} (f : N.A ⊗ M.A ⟶ T)
variable (bal : ((twist A ρ g).obj N).a ▷ M.A ≫ f =
  (α_ N.A A.X M.A).hom ≫ N.A ◁ M.action.braidedLeftAction ≫ f)

include bal in
/-- Move the inverse change of scalars from the first module to the second. -/
theorem untwist_balancing :
    N.a ▷ M.A ≫ f = (α_ N.A A.X M.A).hom ≫
      N.A ◁ ((β_ A.X M.A).hom ≫ M.A ◁ actHom A ρ g ≫ M.a) ≫ f := by
  change (N.A ◁ actHom A ρ g⁻¹ ≫ N.a) ▷ M.A ≫ f =
    (α_ N.A A.X M.A).hom ≫ N.A ◁ ((β_ A.X M.A).hom ≫ M.a) ≫ f at bal
  have eq := congrArg (((N.A ◁ actHom A ρ g) ▷ M.A) ≫ ·) bal
  rw [← comp_whiskerRight_assoc, ← Category.assoc, ← whiskerLeft_comp,
    actHom_comp, inv_mul_cancel, actHom_one, whiskerLeft_id, Category.id_comp] at eq
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    ← Category.assoc _ (β_ A.X M.A).hom, braiding_naturality_left,
    Category.assoc] at eq
  exact eq

include bal in
/-- Sliding the action through the crossing gives the module-linearity square. -/
theorem twisted_crossing_action (loc : IsTwistedLocal A ρ g M) :
    (β_ M.A N.A).hom ▷ A.X ≫ (α_ N.A M.A A.X).hom ≫ N.A ◁ M.a ≫ f =
      (α_ M.A N.A A.X).hom ≫ M.A ◁ N.a ≫ (β_ M.A N.A).hom ≫ f := by
  have eq : ((β_ M.A A.X).hom ≫ (β_ A.X M.A).hom) ≫ M.A ◁ actHom A ρ g ≫ M.a = M.a := by
    change (doubleBraiding M.A A.X).hom ≫ _ = _
    have nat : M.A ◁ actHom A ρ g ≫ (doubleBraiding M.A A.X).hom =
        (doubleBraiding M.A A.X).hom ≫ M.A ◁ actHom A ρ g := by simp [doubleBraiding]
    rw [← Category.assoc, ← nat, Category.assoc, loc, ← whiskerLeft_comp_assoc,
      actHom_comp, inv_mul_cancel, actHom_one, whiskerLeft_id, Category.id_comp]
  rw [braiding_naturality_right_assoc, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, untwist_balancing A ρ g M N f bal,
    whiskerLeft_comp, Iso.hom_inv_id_assoc]
  simpa only [whiskerLeft_comp, Category.assoc] using
    congrArg (fun a => (β_ M.A N.A).hom ▷ A.X ≫ (α_ N.A M.A A.X).hom ≫ N.A ◁ a ≫ f) eq.symm

include bal in
/-- The braiding followed by the twisted quotient is balanced for the untwisted inputs. -/
theorem twisted_crossing_balanced (loc : IsTwistedLocal A ρ g M) :
    M.a ▷ N.A ≫ (β_ M.A N.A).hom ≫ f =
      (α_ M.A A.X N.A).hom ≫ M.A ◁ N.action.braidedLeftAction ≫ (β_ M.A N.A).hom ≫ f := by
  rw [braiding_naturality_left_assoc]
  change (β_ (M.A ⊗ A.X) N.A).hom ≫ _ = _
  rw [braiding_tensor_left_hom]
  simp only [Category.assoc, RightModuleObject.braidedLeftAction, RightModules.action, whiskerLeft_comp]
  have h := congrArg ((α_ M.A N.A A.X).inv ≫ ·) (twisted_crossing_action A ρ g M N f bal loc)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    congrArg (fun a => (α_ M.A A.X N.A).hom ≫ M.A ◁ (β_ A.X N.A).hom ≫ a) h

variable [IsCommMonObj A.X] [HasCoequalizers C]
    [∀ U : C, PreservesColimitsOfSize.{0,0} (tensorLeft U)]
    [∀ U : C, PreservesColimitsOfSize.{0,0} (tensorRight U)]

/-- Descend the ambient braiding to the tensor product with the translated module. -/
def twistedCrossing (loc : IsTwistedLocal A ρ g M) : M ⊗ N ⟶ (twist A ρ g).obj N ⊗ M where
  f := tensorDesc M N _ (twisted_crossing_balanced A ρ g M N _ (tensorQuotient_balanced _ M) loc)
  h := by
    let P := (twist A ρ g).obj N
    let q := tensorQuotient P M
    let c := tensorDesc M N _ (twisted_crossing_balanced A ρ g M N q (tensorQuotient_balanced P M) loc)
    change c ▷ A.X ≫ _ = _ ≫ c
    have eq : tensorQuotient M N ≫ c = (β_ M.A N.A).hom ≫ q := tensorQuotient_desc ..
    apply (cancel_epi (tensorQuotient M N ▷ A.X)).mp
    rw [← comp_whiskerRight_assoc, eq, comp_whiskerRight, Category.assoc,
      tensorQuotient_action, tensorQuotient_action_assoc, eq]
    exact twisted_crossing_action A ρ g M N q (tensorQuotient_balanced P M) loc

/-- The quotient diagram characterizing the crossed map. -/
@[reassoc] theorem quotient_twistedCrossing (loc : IsTwistedLocal A ρ g M) :
    tensorQuotient M N ≫ (twistedCrossing A ρ g M N loc).f =
      (β_ M.A N.A).hom ≫ tensorQuotient ((twist A ρ g).obj N) M :=
  tensorQuotient_desc M N _ (twisted_crossing_balanced A ρ g M N _ (tensorQuotient_balanced _ M) loc)

instance (loc : IsTwistedLocal A ρ g M) : Epi (twistedCrossing A ρ g M N loc) := by
  let f := twistedCrossing A ρ g M N loc
  have : Epi (tensorQuotient M N ≫ f.f) := by rw [quotient_twistedCrossing]; infer_instance
  have ef := epi_of_epi (tensorQuotient M N) f.f
  exact (rightModuleMonad A.X).forget.epi_of_epi_map ef

/-- Naturality in both homogeneous inputs. The map in the second variable
is twisted on the output. -/
theorem twistedCrossing_natural {M' N' : RightModules A.X}
    (loc : IsTwistedLocal A ρ g M) (loc' : IsTwistedLocal A ρ g M')
    (u : M ⟶ M') (v : N ⟶ N') :
    (u ⊗ₘ v) ≫ twistedCrossing A ρ g M' N' loc' =
      twistedCrossing A ρ g M N loc ≫ ((twist A ρ g).map v ⊗ₘ u) := by
  have nat {P Q P' Q' : RightModules A.X} (i : P ⟶ P') (j : Q ⟶ Q') :
      tensorQuotient P Q ≫ (i ⊗ₘ j).f = (i.f ⊗ₘ j.f) ≫ tensorQuotient P' Q' := by
    have eq := Functor.LaxMonoidal.μ_natural (rightModuleMonad A.X).forget i j
    rw [RightModules.forget_tensorator, RightModules.forget_tensorator] at eq
    exact eq.symm
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (tensorQuotient M N)).mp
  change _ ≫ (u ⊗ₘ v).f ≫ _ = _ ≫ (twistedCrossing A ρ g M N loc).f ≫ _
  rw [← Category.assoc, nat, Category.assoc, quotient_twistedCrossing,
    quotient_twistedCrossing_assoc, nat, ← Category.assoc, braiding_naturality, Category.assoc]
  rfl

end CatLib.GaloisAlgebra
