/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:48:48 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Evaluation
public import CatLib.TensorCategory.Module.UnitHom

/-! # The canonical right-module comparison for a monoidal adjunction -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)
namespace TensorFunctor
open MonoidalLeftAction
open scoped MonoidalLeftAction
local notation "A" => Mon.X (inducedUnitAlgebra a)
local notation "e" => a.counit.app (𝟙_ D)
variable [RightRigidCategory C]
local notation "H" => unitInternalHom a

/-- The internal Hom comparison for the action on the target via the tensor functor. -/
abbrev rawModules : D ⥤ RightModules (A) :=
  letI := leftAction F
  ModuleInternalHom.comparison (H)
local notation "J" => rawModules a

theorem comparison_map {V W : D} (f : V ⟶ W) : ((J).map f).f = R.map f :=
  unitInternalHom_map a f

/-- Choose the comparison with exactly R on underlying morphisms. -/
def modules : D ⥤ RightModules (A) where
  obj V := (J).obj V
  map {V W} f := ⟨R.map f,by rw [← comparison_map a f]; exact ((J).map f).h⟩
  map_id V := Monad.Algebra.Hom.ext (R.map_id V)
  map_comp f g := Monad.Algebra.Hom.ext (R.map_comp f g)

def modulesIso : modules a ≅ (J) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    apply Monad.Algebra.Hom.ext
    change R.map f ≫ 𝟙 _ = 𝟙 _ ≫ ((J).map f).f
    rw [comp_id,id_comp,comparison_map])

theorem modules_act (V : D) : ((modules a).obj V).a = act a V :=
  let _ := leftAction F
  ModuleInternalHom.comparison_action (H) V

@[reassoc] theorem lineator_counit (X : C) (Y : D) :
    letI := leftAction F
    F.map (ModuleInternalHom.lineator (H) X Y).hom ≫ a.counit.app (F.obj X ⊗ Y) =
      δ F X (R.obj Y) ≫ F.obj X ◁ a.counit.app Y := by
  let := leftAction F
  let t := ModuleInternalHom.lineator_eval (H) X Y
  simp only [unitInternalHom_eval] at t
  change F.map (ModuleInternalHom.lineator (H) X Y).hom ▷ (𝟙_ D) ≫
    (ρ_ _).hom ≫ a.counit.app (F.obj X ⊗ Y) =
    (δ F X (R.obj Y) ▷ (𝟙_ D) ≫ (α_ _ _ _).hom) ≫
      F.obj X ◁ ((ρ_ _).hom ≫ a.counit.app Y) at t
  rw [rightUnitor_naturality_assoc] at t
  apply (cancel_epi (ρ_ _).hom).mp
  rw [t,whiskerLeft_comp]
  monoidal

def freeIso (X : C) : (rightModuleMonad (A)).free.obj X ≅ (modules a).obj (F.obj X) :=
  letI := leftAction F
  (actionLeft (RightModules (A)) X).mapIso (ModuleInternalHom.comparisonGeneratorIso (H)).symm ≪≫
    ModuleInternalHom.comparisonLineator (H) X (𝟙_ D) ≪≫ (modules a).mapIso (ρ_ (F.obj X))

theorem freeIso_hom (X : C) : (freeIso a X).hom.f = (project a X).hom := by
  let := leftAction F
  change (𝟙 X ⊗ₘ 𝟙 (A)) ≫ (ModuleInternalHom.lineator (H) X (𝟙_ D)).hom ≫
    R.map (ρ_ (F.obj X)).hom = _
  rw [id_tensorHom_id,id_comp]
  apply (a.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit,Adjunction.homEquiv_counit,F.map_comp,assoc,project_counit]
  erw [a.counit.naturality,← assoc,lineator_counit]
  simp only [assoc,Functor.id_map]

theorem freeIso_unit (X : C) :
    (rightModuleMonad (A)).η.app X ≫ (freeIso a X).hom.f = a.unit.app X := by
  rw [freeIso_hom]
  apply (a.homEquiv _ _).symm.injective
  change F.map (((ρ_ X).inv ≫ X ◁ MonObj.one (X := A)) ≫ (project a X).hom) ≫ a.counit.app _ =
    F.map (a.unit.app X) ≫ a.counit.app _
  rw [F.map_comp,F.map_comp,assoc,assoc,project_counit]
  erw [← δ_natural_right_assoc,
    ← whiskerLeft_comp_assoc,one_counit]
  erw [a.left_triangle_components]
  simp

theorem productMap_unit (X : C) (Y : D) :
    a.unit.app X ▷ R.obj Y ≫ productMap a (F.obj X) Y = (leftFormula a X Y).hom := by
  apply (a.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit,Adjunction.homEquiv_counit,F.map_comp,assoc,
    productMap_counit,leftFormula_counit]
  erw [← δ_natural_left_assoc,MonoidalCategory.tensorHom_def,
    ← comp_whiskerRight_assoc,a.left_triangle_components,id_whiskerRight,id_comp]
  rfl

/-- For the induced action, the tensorator composed with the adjunction
unit is precisely the internal Hom lineator. -/
theorem productMap_lineator (X : C) (Y : D) :
    letI := leftAction F
    a.unit.app X ▷ R.obj Y ≫ productMap a (F.obj X) Y =
      (ModuleInternalHom.lineator (H) X Y).hom := by
  let := leftAction F
  rw [productMap_unit]
  apply (a.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, leftFormula_counit]
  exact (lineator_counit a X Y).symm

local notation "K" => modules a
theorem right_action (X : D) :
    ((K).obj X).a = productMap a X (𝟙_ D) ≫ R.map (ρ_ X).hom := by
  rw [modules_act]
  apply (a.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit,Adjunction.homEquiv_counit,act_counit,F.map_comp,assoc]
  erw [a.counit.naturality,productMap_counit_assoc]
  rfl


omit [RightRigidCategory C] in
/-- Any left action with this specified transpose is the one induced by
the tensorator and the left unitor. -/
theorem left_action_of_counit (Y : D) (l : A ⊗ R.obj Y ⟶ R.obj Y)
    (ev : F.map l ≫ a.counit.app Y =
      δ F (R.obj (𝟙_ D)) (R.obj Y) ≫ (e ⊗ₘ a.counit.app Y) ≫ (λ_ Y).hom) :
    l = productMap a (𝟙_ D) Y ≫ R.map (λ_ Y).hom := by
  apply (a.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, ev, F.map_comp, assoc]
  erw [a.counit.naturality, productMap_counit_assoc]
  rfl

/-- Balancedness depends only on the displayed action, and is independent
of the choice of central structure used to obtain it. -/
theorem balanced_of_left_action (X Y : D) (l : A ⊗ R.obj Y ⟶ R.obj Y)
    (left : l = productMap a (𝟙_ D) Y ≫ R.map (λ_ Y).hom) :
    ((K).obj X).a ▷ R.obj Y ≫ productMap a X Y =
      (α_ _ _ _).hom ≫ R.obj X ◁ l ≫ productMap a X Y := by
  rw [right_action,left,comp_whiskerRight,whiskerLeft_comp,assoc,assoc (R.obj X ◁ _)]
  let := a.rightAdjointLaxMonoidal
  unfold productMap
  erw [μ_natural_left,μ_natural_right,← Functor.LaxMonoidal.associativity_assoc,
    ← R.map_comp,triangle]

theorem productMap_action (X Y : D) :
    productMap a X Y ▷ A ≫ ((K).obj (X ⊗ Y)).a =
      (α_ _ _ _).hom ≫ R.obj X ◁ ((K).obj Y).a ≫ productMap a X Y := by
  rw [right_action,right_action,whiskerLeft_comp,assoc (R.obj X ◁ _)]
  let := a.rightAdjointLaxMonoidal
  unfold productMap
  erw [μ_natural_right,← Functor.LaxMonoidal.associativity_assoc,← R.map_comp,
    ← rightUnitor_tensor_hom]
  rfl

end TensorFunctor
end CatLib
