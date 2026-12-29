/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:33:09 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Annihilator
public import CatLib.TensorCategory.Module.ActionEnd.Algebra
public import CatLib.TensorCategory.Module.ActionEnd.Tensor

/-! # The natural action of the adjoint algebra -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category MonObj
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open TensorFunctor

theorem induced_unit {B D : Type*} [Category* B] [Category* D] [MonoidalCategory B]
    [MonoidalCategory D] {F : B ⥤ D} [F.Monoidal] {I : D ⥤ B} (a : F ⊣ I) :
    Functor.LaxMonoidal.ε F ≫ F.map η[(inducedUnitAlgebra a).X] ≫ a.counit.app (𝟙_ D) = 𝟙 _ := by
  let := leftAction F
  let A := (inducedUnitAlgebra a).X
  have t := ModuleInternalHom.identity_eval (unitInternalHom a (𝟙_ D))
  rw [unitInternalHom_eval] at t
  change F.map η[A] ▷ (𝟙_ D) ≫ (ρ_ (F.obj A)).hom ≫ a.counit.app (𝟙_ D) =
    Functor.OplaxMonoidal.η F ▷ (𝟙_ D) ≫ (λ_ (𝟙_ D)).hom at t
  rw [rightUnitor_naturality_assoc] at t
  apply (cancel_epi (ρ_ (𝟙_ D)).hom).mp
  erw [← rightUnitor_naturality_assoc,t,← comp_whiskerRight_assoc,Functor.Monoidal.ε_η,
    id_whiskerRight,id_comp,comp_id]
  monoidal

open MonoidalOpposite DualModuleCategory TensorFunctor
variable (k : Type*) [Field k] (C M : Type*) [Category* C] [Category* M]
    [FiniteMultitensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
attribute [local instance] actionLeft_preservesFiniteColimits additiveRight
local notation "D" => DualModuleCategory C M k
local notation "J" => centerAction C M k
attribute [local instance] endofunctorMonoidalCategory
local notation "L" => liftAdj k C M


/-- The adjoint algebra after forgetting its half-braiding. -/
def underlying : Mon C :=
  (Center.forget C).mapMon.obj (inducedUnitAlgebra (L))

local notation "A" => underlying k C M

theorem counit_app (m : M) :
    ((L).counit.app (𝟙_ (D))).unmop.hom.hom.app m = ((adj k C M).counit.app (identity k C M)).hom.app m := by
  let P := (crossings k C M).obj (𝟙_ (D))
  let a := (RelativeCenter.liftRight (rawAdj k C M)).2
  have e := a.map_restrictFullyFaithful_counit_app
    (Functor.FullyFaithful.id _) (Functor.FullyFaithful.ofFullyFaithful (crossings k C M))
    («L» := (J) ⋙ Center.forget (D)) (R := lift k C M)
    (actionComparison k C M) (Iso.refl _) (𝟙_ (D))
  simp only [Iso.refl_inv, NatTrans.id_app] at e
  erw [CategoryTheory.Functor.map_id,id_comp] at e
  have j := congrArg (fun f => f.f.unmop) e
  change _ = 𝟙 _ ≫ (a.counit.app P).f.unmop at j
  rw [id_comp] at j
  have i := congrArg Quiver.Hom.unmop (RelativeCenter.liftRight_counit (rawAdj k C M) P)
  exact congrArg (fun f => f.app m) (j.trans (i.trans raw_evaluation))

def operations : NaturalAction (A) M where
  act := ((L).counit.app (𝟙_ (D))).unmop.hom.hom
  one m := by
    have t := congrArg (fun f => f.unmop.hom.hom.app m) (induced_unit (L))
    change ((𝟙 _ ≫ (λₗ[C] m).inv) ≫ (η[(inducedUnitAlgebra (L)).X]).f ⊵ₗ m ≫
      ((L).counit.app (𝟙_ (D))).unmop.hom.hom.app m) = 𝟙 _ at t
    rw [id_comp,Iso.inv_comp_eq,comp_id] at t
    change (𝟙 _ ≫ (η[(inducedUnitAlgebra (L)).X]).f) ⊵ₗ m ≫ _ = _
    rw [id_comp]
    exact t
  mul m := by
    have t := congrArg (fun f => f.unmop.hom.hom.app m) (inducedUnit_mul_counit (L))
    let X := (A).X
    let q := ((L).counit.app (𝟙_ (D))).unmop.hom.hom.app m
    change ((𝟙 _ ≫ (αₗ X X m).inv) ≫ (μ[(inducedUnitAlgebra (L)).X]).f ⊵ₗ m ≫ q) =
      (X ⊴ₗ q ≫ q) ≫ 𝟙 _ at t
    rw [id_comp,Iso.inv_comp_eq,comp_id] at t
    change (𝟙 _ ≫ (μ[(inducedUnitAlgebra (L)).X]).f) ⊵ₗ m ≫ _ = _
    rw [id_comp]
    exact t

end CatLib.ActionEnd
