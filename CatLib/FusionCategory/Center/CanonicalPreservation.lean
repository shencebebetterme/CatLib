/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:19:40 +08:00
-/
module

public import CatLib.FusionCategory.Center.LagrangianTransport
public import CatLib.FusionCategory.LagrangianMorphisms
public import CatLib.TensorCategory.Module.MoritaTensorEquivalence
public import CatLib.CategoryTheory.Monoidal.Isomorphic

/-! # The canonical algebra is preserved by induced equivalences -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {C : Type*} [Category* C] [MonoidalCategory C] (F : C ⥤ C) [F.Monoidal] [F.IsEquivalence]
local notation "U" => Center.forget C
local notation "E" => mapEquivalence F

theorem mapEquivalence_forget : MonoidallyIsomorphic ((E) ⋙ U) ((U) ⋙ F) := by
  let i : (E) ⋙ (U) ≅ (U) ⋙ F :=
    NatIso.ofComponents (fun X => Iso.refl (F.obj X.1)) (fun f =>
      (Category.comp_id (F.map f.f)).trans (Category.id_comp _).symm)
  refine ⟨i,⟨?_,fun X Y => ?_⟩⟩
  · change (𝟙 _ ≫ 𝟙 _ ≫ ε F) ≫ 𝟙 _ = ε F ≫ F.map (𝟙 _)
    simp
  · change (𝟙 _ ≫ 𝟙 _ ≫ μ F X.1 Y.1) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ F _ _ ≫ F.map (𝟙 _)
    simp

omit [F.IsEquivalence] in
theorem map_tensorUnit_mul :
    μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom ≫ η F =
      (η F ⊗ₘ η F) ≫ (λ_ (𝟙_ C)).hom := by
  rw [← left_unitality_hom,Category.assoc,μ_δ_assoc, MonoidalCategory.tensorHom_def,Category.assoc,
    Category.assoc,leftUnitor_naturality]

section
variable [RightRigidCategory (Center C)] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "L" => TensorFunctor.inducedUnitAlgebra a
local notation "B" => CategoryTheory.Functor.obj (CategoryTheory.Functor.mapMon (mapEquivalence F)) (TensorFunctor.inducedUnitAlgebra a)

def canonicalMap : (B).X ⟶ (L).X :=
  a.homEquiv _ _ (F.map (a.counit.app (𝟙_ C)) ≫ η F)

omit [RightRigidCategory (Center C)] in
theorem canonicalMap_fac :
    (canonicalMap F a).f ≫ a.counit.app (𝟙_ C) = F.map (a.counit.app (𝟙_ C)) ≫ η F :=
  (a.homEquiv _ _).symm_apply_apply _

instance canonicalMap_isMonHom : IsMonHom (canonicalMap F a) where
  one_hom := by
    apply (a.homEquiv _ _).symm.injective
    change (((𝟙 _ ≫ ε F) ≫ F.map (MonObj.one (X := (L).X)).f) ≫ (canonicalMap F a).f) ≫
      a.counit.app _ = (MonObj.one (X := (L).X)).f ≫ a.counit.app _
    erw [Category.assoc,canonicalMap_fac,Category.assoc,← F.map_comp_assoc,inducedUnit_one_counit,
      F.map_id,Category.id_comp,Category.id_comp,ε_η]
    rfl
  mul_hom := by
    apply (a.homEquiv _ _).symm.injective
    let f := canonicalMap F a
    change (((𝟙 _ ≫ μ F _ _) ≫ F.map (MonObj.mul (X := (L).X)).f) ≫ f.f) ≫ a.counit.app _ =
      ((f.f ⊗ₘ f.f) ≫ (MonObj.mul (X := (L).X)).f) ≫ a.counit.app _
    erw [Category.assoc,Category.assoc (f.f ⊗ₘ f.f),inducedUnit_mul_counit,
      tensorHom_comp_tensorHom_assoc,canonicalMap_fac,Category.id_comp,Category.assoc,
      ← F.map_comp_assoc,inducedUnit_mul_counit,F.map_comp,Category.assoc,
      ← μ_natural_assoc,map_tensorUnit_mul,tensorHom_comp_tensorHom_assoc]

end

section
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {D : Type*} [Category* D]
    [FusionCategory k D] (P : D ⥤ D) [P.Monoidal] [P.IsEquivalence] [P.Additive] [P.Linear k]
attribute [local instance] centerRigid FusionCategory.center

def canonicalIso : (mapEquivalence P).mapMon.obj (canonicalAlgebra k D) ≅ canonicalAlgebra k D := by
  let f := canonicalMap P (FusionCategory.centralInductionAdjunction k D)
  letI : IsIso f := (transportedAlgebra_lagrangian (linearMapEquivalence (k := k) P)).isIso
    (canonicalAlgebra_lagrangian k D) f
  exact Mon.mkIso' (M := ((mapEquivalence P).mapMon.obj (canonicalAlgebra k D)).X)
    (N := (canonicalAlgebra k D).X) (asIso f)

end
end CatLib.FusionCenter
