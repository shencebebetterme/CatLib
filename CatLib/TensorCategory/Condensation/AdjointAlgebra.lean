/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:43:44 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.Extensions
public import CatLib.TensorCategory.Condensation.FreeTensor
public import CatLib.TensorCategory.Module.InducedUnitTransport

/-! # Algebras under monoidal adjunctions

The image of the tensor unit under a lax monoidal right adjoint agrees
as an algebra with the internal end of the unit. For the free module
adjunction this algebra is the original base algebra. Combining the
two observations computes the image of any commutative algebra under
a right adjoint by using the composite with free induction.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj Limits

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Adjunction

variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal]

/-- The counit is an algebra morphism on monoid objects. -/
theorem isMonHom_counit (A : Mon D) :
    IsMonHom (show (F.mapMon.obj (R.mapMon.obj A)).X ⟶ A.X from a.counit.app A.X) := by
  have e := (a.mapMon.counit.app A).isMonHom_hom
  change IsMonHom (show (F.mapMon.obj (R.mapMon.obj A)).X ⟶ A.X from
    𝟙 _ ≫ a.counit.app A.X ≫ 𝟙 _) at e
  simpa only [Category.comp_id, Category.id_comp] using e

/-- The algebra structure on the right-adjoint image of the tensor unit
agrees with the internal endomorphism algebra. -/
def TensorFunctor.inducedUnitIso :
    inducedUnitAlgebra a ≅ R.mapMon.obj (Mon.trivial D) := by
  let T := Mon.trivial D
  let p := a.counit.app (𝟙_ D)
  refine (induced_of_universal a (R.mapMon.obj T) p (fun X => (a.homEquiv X _).symm.bijective)
    ?_).some.symm
  rw [← Category.assoc]
  exact (isMonHom_counit a T).mul_hom

end Adjunction

/-- A monoidal right adjoint to a braided functor preserves the braiding
in the lax sense. -/
@[instance_reducible] def laxBraidedRightAdjoint
    {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal] :
    R.LaxBraided where
  toLaxMonoidal := inferInstance
  braided X Y := by
    apply (a.homEquiv _ _).symm.injective
    rw [a.homEquiv_counit, a.homEquiv_counit, F.map_comp, F.map_comp, Category.assoc,
      Category.assoc, ← Functor.comp_map, a.counit.naturality, Functor.id_map,
      ← Category.assoc, a.map_μ_comp_counit_app_tensor, a.map_μ_comp_counit_app_tensor,
      Functor.map_braiding, Category.assoc, Category.assoc, Category.assoc,
      Functor.Monoidal.μ_δ_assoc]
    exact _ ≫= BraidedCategory.braiding_naturality (a.counit.app X) (a.counit.app Y)

/-- A commutative algebra remains commutative under the lax right
adjoint of a braided monoidal functor. -/
theorem TensorFunctor.rightAdjoint_comm
    {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal]
    (B : D) [MonObj B] [IsCommMonObj B] :
    IsCommMonObj (R.mapMon.obj (Mon.mk B)).X := by
  let := laxBraidedRightAdjoint a
  exact (R.mapCommMon.obj (CommMon.mk B)).comm

namespace RightModules

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (A : C) [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- The adjunction defining free right modules is monoidal for the
balanced tensor product. This is the argument of Ce Shen in the proof
of monoidality of extension of scalars. -/
theorem freeAdjunction_monoidal : (rightModuleMonad A).adj.IsMonoidal := by
  let := (rightModuleMonad A).adj.leftAdjointOplaxMonoidal
  exact inferInstanceAs (rightModuleMonad A).adj.IsMonoidal

/-- Forgetting the algebra unit in the module category recovers the base
algebra, including its multiplication. -/
def forgetUnitAlgebraIso :
    (rightModuleMonad A).forget.mapMon.obj (Mon.trivial (RightModules A)) ≅ Mon.mk A := by
  let U := (rightModuleMonad A).forget
  let T := U.mapMon.obj (Mon.trivial (RightModules A))
  let e : T.X ≅ A := Iso.refl _
  let I := 𝟙_ (RightModules A)
  let m : IsMonHom e.hom := by
    constructor
    · change (Functor.LaxMonoidal.ε U ≫ U.map (𝟙 I)) ≫ 𝟙 A = η[A]
      erw [U.map_id, Category.comp_id, Category.comp_id]
      change η[A] ≫ (𝟙 A ≫ 𝟙 A) = η[A]
      simp
    · change (Functor.LaxMonoidal.μ U I I ≫ U.map (λ_ I).hom) ≫ 𝟙 A =
        (𝟙 A ⊗ₘ 𝟙 A) ≫ μ[A]
      erw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp,
        unitors_equal, forget_tensorator]
      exact LocalModules.quotient_rightUnitor A I
  exact Mon.mkIso' (M := T.X) (N := A) e

end RightModules

section Composite

variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal]
    (A : D) [MonObj A] [IsCommMonObj A] [HasCoequalizers D]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- Internal endomorphisms of the regular module for the action restricted
along `F` recover the algebra structure on `R(A)`. -/
def TensorFunctor.inducedUnitFreeIso :
    inducedUnitAlgebra (a.comp (rightModuleMonad A).adj) ≅ R.mapMon.obj (Mon.mk A) := by
  let := RightModules.freeAdjunction_monoidal A
  exact inducedUnitIso (a.comp (rightModuleMonad A).adj) ≪≫
    (Functor.mapMonCompIso.app _) ≪≫ R.mapMon.mapIso (RightModules.forgetUnitAlgebraIso A)

end Composite

end CatLib
