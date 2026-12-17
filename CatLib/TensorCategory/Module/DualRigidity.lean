/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 03:44:32 +08:00
-/
module

public import CatLib.TensorCategory.Module.AdjointLineator
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple
public import CatLib.FusionCategory.ReverseTensor
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing

/-! # Duals of module endofunctors

In composition order an adjunction `F ⊣ G` gives the pairing with unit
`Id → G ∘ F` and counit `F ∘ G → Id`. Over a rigid acting category both
adjoints of a linear endofunctor on a finite semisimple module category
belong to the same category of right exact module functors. See EGNO §7.12.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace ModuleAdjunction
section Scalars
variable (k : Type*) [Semiring k] {M N : Type*} [Category* M] [Category* N]
  [Preadditive M] [Preadditive N] [Linear k M] [Linear k N]
  {F : M ⥤ N} {G : N ⥤ M} (a : F ⊣ G)

include a

/-- For `F ⊣ G`, linearity of `F` gives `G(r • f) = r • G(f)` by counit naturality. -/
theorem rightAdjoint_kLinear [F.Linear k] : G.Linear k where
  map_smul {X Y} f r := by
    apply (a.homEquiv _ _).symm.injective
    have nat (q : X ⟶ Y) : F.map (G.map q) ≫ a.counit.app Y = a.counit.app X ≫ q :=
      a.counit.naturality q
    simp only [Adjunction.homEquiv_counit, Functor.map_smul, Linear.smul_comp, nat, Linear.comp_smul]

/-- For `F ⊣ G`, linearity of `G` gives `F(r • f) = r • F(f)` by unit naturality. -/
theorem leftAdjoint_kLinear [G.Linear k] : F.Linear k where
  map_smul {X Y} f r := by
    apply (a.homEquiv _ _).injective
    have nat (q : X ⟶ Y) : a.unit.app X ≫ G.map (F.map q) = q ≫ a.unit.app Y :=
      (a.unit.naturality q).symm
    simp only [Adjunction.homEquiv_unit, Functor.map_smul, Linear.comp_smul, nat, Linear.smul_comp]
end Scalars

variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
  {P Q : ModuleFunctor C M M} (a : P.toFunctor ⊣ Q.toFunctor)
  (mate : ∀ (X : C) (n : M), P.toFunctor.map (μₗ Q.toFunctor X n) ≫ a.counit.app (X ⊙ₗ n) =
    δₗ P.toFunctor X (Q.toFunctor.obj n) ≫ X ⊴ₗ a.counit.app n)

/-- With mate lineators, the adjunction unit and counit are a dual pairing in
the monoidal category of module endofunctors with tensor `F ⋙ G`. -/
@[instance_reducible] def exactPairing : ExactPairing P Q where
  coevaluation' := moduleUnit a mate
  evaluation' := moduleCounit a mate
  coevaluation_evaluation' := by
    apply ModuleFunctor.Hom.ext
    ext m
    change a.unit.app _ ≫ 𝟙 _ ≫ Q.toFunctor.map (a.counit.app m) = 𝟙 _ ≫ 𝟙 _
    simp [a.right_triangle_components]
  evaluation_coevaluation' := by
    apply ModuleFunctor.Hom.ext
    ext m
    change P.toFunctor.map (a.unit.app m) ≫ 𝟙 _ ≫ a.counit.app _ = 𝟙 _ ≫ 𝟙 _
    simp [a.left_triangle_components]

end ModuleAdjunction

variable (k : Type*) [Field k] (C M : Type*) [Category* C] [MonoidalCategory C] [RigidCategory C]
  [Category* M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M] [MonoidalLeftAction C M]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- For a finite abelian `M` with projective objects, the two duals of a right-exact
linear module endofunctor in diagrammatic order are its left and right adjoints. -/
@[instance_reducible] def rightExactModuleFunctorRigid [∀ m : M, Projective m] :
    RigidCategory (RightExactModuleFunctor C M M k) where
  rightDual P := by
    let F := P.obj.toFunctor
    letI : F.Linear k := P.property.2
    letI : PreservesFiniteColimits F := P.property.1
    letI : F.Additive := rightExactFunctor_le_additiveFunctor _ _ _ P.property.1
    letI : F.IsLeftAdjoint := FiniteRightAdjoint.isLeftAdjoint k F
    let a := Adjunction.ofIsLeftAdjoint F
    let G := F.rightAdjoint
    letI : G.IsRightAdjoint := a.isRightAdjoint
    letI : G.Additive := leftExactFunctor_le_additiveFunctor _ _ G (inferInstanceAs (PreservesFiniteLimits G))
    letI : F.LeftLinear C := P.obj.linear
    let Q : RightExactModuleFunctor C M M k :=
      ⟨{ toFunctor := G, linear := ModuleAdjunction.rightAdjointLinear (C := C) a },
        ⟨(exact_of_all_projective G).2, ModuleAdjunction.rightAdjoint_kLinear k a⟩⟩
    letI : ExactPairing P.obj Q.obj := ModuleAdjunction.exactPairing (P := P.obj) (Q := Q.obj) a
      (ModuleAdjunction.lineator_counit a)
    exact {
      rightDual := Q
      exact := @ExactPairing.ofFullyFaithful _ _ _ _ _ _ (rightExactModuleFunctor C M M k).ι
        _ _ _ P Q (inferInstanceAs (ExactPairing P.obj Q.obj)) }
  leftDual Q := by
    let G := Q.obj.toFunctor
    letI : G.Linear k := Q.property.2
    letI : G.Additive := rightExactFunctor_le_additiveFunctor _ _ _ Q.property.1
    letI : PreservesFiniteLimits G := (exact_of_all_projective G).1
    letI : G.IsRightAdjoint := FiniteLeftAdjoint.isRightAdjoint k G
    let a := Adjunction.ofIsRightAdjoint G
    let F := G.leftAdjoint
    letI : F.IsLeftAdjoint := a.isLeftAdjoint
    letI : G.LeftLinear C := Q.obj.linear
    letI : F.LeftLinear C := ModuleAdjunction.leftAdjointLinear (C := C) a
    let P : RightExactModuleFunctor C M M k :=
      ⟨{ toFunctor := F, linear := inferInstance },
        ⟨inferInstanceAs (PreservesFiniteColimits F), ModuleAdjunction.leftAdjoint_kLinear k a⟩⟩
    letI : ExactPairing P.obj Q.obj := ModuleAdjunction.exactPairing (P := P.obj) (Q := Q.obj) a
      (fun X => (ModuleAdjunction.mate_iff a X).mp (ModuleAdjunction.unit_colineator a X))
    exact {
      leftDual := P
      exact := @ExactPairing.ofFullyFaithful _ _ _ _ _ _ (rightExactModuleFunctor C M M k).ι
        _ _ _ P Q (inferInstanceAs (ExactPairing P.obj Q.obj)) }

/-- For every finite semisimple module category over rigid `C`, its dual category
`Fun_C(M,M)` with tensor `F ⊗ G = F ∘ G` is rigid. -/
@[instance_reducible] def dualModuleCategoryRigid (hM : ∀ m : M, IsFiniteSemisimple m) :
    RigidCategory (DualModuleCategory C M k) := by
  letI (m : M) : Projective m := projective_of_semisimple hM m
  letI := rightExactModuleFunctorRigid k C M
  infer_instance

end CatLib
