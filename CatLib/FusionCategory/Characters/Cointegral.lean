/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:57:05 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.PerfectEvaluation
public import CatLib.TensorCategory.Distinguished.DoubleAdjoint
public import CatLib.TensorCategory.Center.FiniteInducedModules
public import CatLib.TensorCategory.Center.FactorizableCenter
public import CatLib.TensorCategory.Distinguished.FactorizableUnimodular

/-! # Central induction and the Frobenius functional -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory (Center C)]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "H" => TensorFunctor.unitInternalHom a

/-- The projection formula at the unit. -/
def inducedProjection (Z : Center C) : Z ⊗ I.obj (𝟙_ C) ≅ I.obj Z.1 :=
  ModuleInternalHom.lineator (H) Z (𝟙_ C) ≪≫ I.mapIso (ρ_ Z.1)

variable {D : C} (m : I.obj D ⊗ I.obj (𝟙_ C) ⟶ I.obj D)
    (hm : m.f ≫ a.counit.app D =
      (a.counit.app D ⊗ₘ a.counit.app (𝟙_ C)) ≫ (ρ_ D).hom)

include hm in
theorem inducedProjection_action {Z : Center C} (f : Z ⟶ I.obj D) :
    f ▷ I.obj (𝟙_ C) ≫ m = (inducedProjection a Z).hom ≫ I.map (f.f ≫ a.counit.app D) := by
  apply (a.homEquiv _ _).symm.injective
  change (f.f ▷ (I.obj (𝟙_ C)).1 ≫ m.f) ≫ a.counit.app D =
    (((ModuleInternalHom.lineator (H) Z (𝟙_ C)).hom.f ≫ (I.map (ρ_ Z.1).hom).f) ≫
      (I.map (f.f ≫ a.counit.app D)).f) ≫ a.counit.app D
  erw [assoc, hm, assoc, a.counit.naturality, assoc, a.counit.naturality_assoc,
    inducedLineator_counit_assoc]
  change _ = Z.1 ◁ a.counit.app (𝟙_ C) ≫ (ρ_ Z.1).hom ≫ f.f ≫ a.counit.app D
  erw [tensorHom_def', assoc, ← whisker_exchange_assoc f.f (a.counit.app (𝟙_ C))]
  monoidal

include hm in
/-- A functional representing the second right adjoint pairs the two induced
objects perfectly, even when the distinguished object is nontrivial. -/
theorem perfect_induced (l : I.obj D ⟶ 𝟙_ (Center C))
    (hl : ∀ X, Function.Bijective (fun f : X ⟶ D => I.map f ≫ l)) :
    PerfectEvaluation (m ≫ l) := by
  intro Z
  let i := inducedProjection a Z
  have h := i.symm.homFromEquiv.bijective.comp
    ((hl Z.1).comp (a.homEquiv Z D).symm.bijective)
  convert h using 1
  funext f
  change _ = i.hom ≫ I.map (f.f ≫ a.counit.app D) ≫ l
  rw [← assoc, inducedProjection_action a m hm, assoc]

end

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C]
  [FiniteTensorCategory k C]

attribute [local instance] centerRigid
include k in
/-- Unimodularity of the center, by factorizability. -/
theorem center_unimodular :
    letI := CentralEnd.finiteTensor k C
    IsUnimodularCategory (Center C) := by
  let := CentralEnd.finiteTensor k C
  obtain ⟨P, c, f, T, _, h⟩ := exists_factorizable_center k C
  exact isUnimodular_of_isFactorizable k (Center C) T h

variable {C} {I : C ⥤ Center C} (a : Center.forget C ⊣ I)

include k a in
theorem exists_cointegral {D : C} (h : IsDistinguishedObject D) :
    ∃ l : I.obj D ⟶ 𝟙_ (Center C), ∀ X,
      Function.Bijective (fun f : X ⟶ D => I.map f ≫ l) := by
  let := CentralEnd.finiteTensor k C
  let := CentralEnd.forget_isTensorFunctor k C
  let := CentralEnd.induction_preservesFiniteColimits k a
  exact TensorFunctor.exists_relative_counit k a
    (Radford.pairing k (center_unimodular k C)) (Radford.pairing k h)

include k a in
/-- The adjoint algebra is Frobenius in a unimodular category. -/
theorem exists_perfect_classFunction (h : IsUnimodularCategory C) :
    ∃ l : I.obj (𝟙_ C) ⟶ 𝟙_ (Center C),
      PerfectEvaluation ((MonObj.mul (X := (TensorFunctor.inducedUnitAlgebra a).X)).f ≫ l.f) := by
  let := centerRigid (C := C)
  obtain ⟨l,hl⟩ := exists_cointegral k a h
  let m := MonObj.mul (X := (TensorFunctor.inducedUnitAlgebra a).X)
  have hm := inducedUnit_mul_counit a
  rw [unitors_equal] at hm
  obtain ⟨p,hp⟩ := (perfect_induced a m hm l hl).pairing
  let q := mapExactPairing (Center.forget C) (I.obj (𝟙_ C)) (I.obj (𝟙_ C))
  have he : q.evaluation' = m.f ≫ l.f := by
    change 𝟙 _ ≫ p.evaluation'.f ≫ 𝟙 _ = _
    rw [hp, id_comp, comp_id]
    rfl
  exact ⟨l, he ▸ perfectEvaluation q⟩

end CatLib.FusionCenter
