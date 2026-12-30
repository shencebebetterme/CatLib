/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:19:40 +08:00
-/
module

public import CatLib.FusionCategory.Center.LagrangianTransport
public import CatLib.FusionCategory.Center.AutomorphismInduction
public import CatLib.FusionCategory.LagrangianMorphisms
public import CatLib.CategoryTheory.AdjunctionSquare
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
variable {B C : Type*} [Category* B] [Category* C] [MonoidalCategory B] [MonoidalCategory C]
    (F : B ⥤ C) [F.Monoidal] [F.IsEquivalence]

omit [F.IsEquivalence] in
theorem map_tensorUnit_mul :
    μ F (𝟙_ B) (𝟙_ B) ≫ F.map (λ_ (𝟙_ B)).hom ≫ η F =
      (η F ⊗ₘ η F) ≫ (λ_ (𝟙_ C)).hom := by
  rw [← left_unitality_hom,Category.assoc,μ_δ_assoc, MonoidalCategory.tensorHom_def,Category.assoc,
    Category.assoc,leftUnitor_naturality]

section
variable {I : B ⥤ Center B} {J : C ⥤ Center C}
    (a : Center.forget B ⊣ I) (b : Center.forget C ⊣ J)
local notation "L" => TensorFunctor.inducedUnitAlgebra a
local notation "L₂" => TensorFunctor.inducedUnitAlgebra b
local notation "T" => CategoryTheory.Functor.obj (CategoryTheory.Functor.mapMon (mapEquivalence F)) (TensorFunctor.inducedUnitAlgebra a)

/-- Transposing the transported counit compares the two canonical center algebras. -/
def canonicalMap : (T).X ⟶ (L₂).X :=
  b.homEquiv _ _ (F.map (a.counit.app (𝟙_ B)) ≫ η F)

theorem canonicalMap_fac :
    (canonicalMap F a b).f ≫ b.counit.app (𝟙_ C) = F.map (a.counit.app (𝟙_ B)) ≫ η F :=
  (b.homEquiv _ _).symm_apply_apply _

instance canonicalMap_isIso : IsIso (canonicalMap F a b) := by
  have h := isIso_rightAdjointComparison a b (mapEquivalence F) F (inductionForgetIso F)
    (X := 𝟙_ B) (εIso F).symm
  change IsIso (b.homEquiv (T).X (𝟙_ C) (𝟙 _ ≫ F.map (a.counit.app (𝟙_ B)) ≫ η F)) at h
  rw [Category.id_comp] at h
  exact h

variable [RightRigidCategory (Center B)] [RightRigidCategory (Center C)]

instance canonicalMap_isMonHom : IsMonHom (canonicalMap F a b) where
  one_hom := by
    apply (b.homEquiv _ _).symm.injective
    change (((𝟙 _ ≫ ε F) ≫ F.map (MonObj.one (X := (L).X)).f) ≫ (canonicalMap F a b).f) ≫
      b.counit.app _ = (MonObj.one (X := (L₂).X)).f ≫ b.counit.app _
    erw [Category.assoc,canonicalMap_fac,Category.assoc,← F.map_comp_assoc,inducedUnit_one_counit,
      F.map_id,Category.id_comp,Category.id_comp,ε_η]
    exact (inducedUnit_one_counit b).symm
  mul_hom := by
    apply (b.homEquiv _ _).symm.injective
    let f := canonicalMap F a b
    change (((𝟙 _ ≫ μ F _ _) ≫ F.map (MonObj.mul (X := (L).X)).f) ≫ f.f) ≫ b.counit.app _ =
      ((f.f ⊗ₘ f.f) ≫ (MonObj.mul (X := (L₂).X)).f) ≫ b.counit.app _
    erw [Category.assoc,Category.assoc (f.f ⊗ₘ f.f),inducedUnit_mul_counit,
      tensorHom_comp_tensorHom_assoc,canonicalMap_fac,Category.id_comp,Category.assoc,
      ← F.map_comp_assoc,inducedUnit_mul_counit,F.map_comp,Category.assoc,
      ← μ_natural_assoc,map_tensorUnit_mul,tensorHom_comp_tensorHom_assoc]

/-- No characteristic or finiteness assumption is needed for functoriality
of the canonical algebra once the two right adjoints exist. -/
def canonicalIsoOfAdjunction : (T) ≅ (L₂) :=
  Mon.mkIso' (M := (T).X) (N := (L₂).X) (asIso (canonicalMap F a b))

end

section
variable {k : Type*} [Field k] [IsAlgClosed k] {D D' : Type*} [Category* D] [Category* D']
    [FusionCategory k D] [FusionCategory k D'] (P : D ⥤ D') [P.Monoidal] [P.IsEquivalence]
attribute [local instance] centerRigid

def canonicalIso : (mapEquivalence P).mapMon.obj (canonicalAlgebra k D) ≅ canonicalAlgebra k D' :=
  canonicalIsoOfAdjunction P (FusionCategory.centralInductionAdjunction k D)
    (FusionCategory.centralInductionAdjunction k D')

end
end CatLib.FusionCenter
