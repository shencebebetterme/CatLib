/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:41:30 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Algebra
public import CatLib.TensorCategory.Deequivariantization.Recovery

/-! # Comparison with modules over the induced central algebra -/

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
variable [RigidCategory C]
local notation "H" => unitInternalHom a

section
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

theorem lineator_counit (X : C) (Y : D) :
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

end

open Limits
section
variable {E M : Type*} [Category.{v} E] [Category.{v} M] [MonoidalCategory E]
    [MonoidalCategory M] [RigidCategory E] [Abelian M]
    {G : E ⥤ M} [G.Monoidal] {U : M ⥤ E} (b : G ⊣ U)

/-- No semisimplicity is needed when the faithful right adjoint is exact. -/
theorem modules_equivalence [U.Faithful] [PreservesFiniteColimits U] :
    (modules b).IsEquivalence := by
  let := leftAction G
  let h := unitInternalHom b
  let := Functor.Faithful.of_iso (unitInternalHomIso b).symm
  let := preservesFiniteColimits_of_natIso (unitInternalHomIso b).symm
  let : (rawModules b).IsEquivalence := (ModuleInternalHom.reconstructionOfFaithful h).isEquivalence_functor
  exact Functor.isEquivalence_of_iso (modulesIso b).symm

end
end TensorFunctor
end CatLib
