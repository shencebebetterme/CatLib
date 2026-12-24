/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:13:07 +08:00
-/
module

public import CatLib.TensorCategory.Module.TensorFunctorReconstruction
public import CatLib.TensorCategory.Module.InternalHomModuleFunctor

/-! # Naturality of the projection formula in the tensor factor

For a strong monoidal functor with right adjoint `R`, the restricted
left action identifies `X ⊗ R(V)` with `R(F(X) ⊗ V)`. Specializing at the
unit yields the natural isomorphism used in Etingof–Ostrik 3.20.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)

/-- The right adjoint acts on arrows by postcomposition in the internal Hom. -/
theorem unitInternalHom_map {U V : D} (g : U ⟶ V) :
    letI := leftAction F
    (ModuleInternalHom.functor (unitInternalHom a)).map g = R.map g := by
  let := leftAction F
  let b : R.obj U ⟶ R.obj V := (ModuleInternalHom.functor (unitInternalHom a)).map g
  have h := ModuleInternalHom.functor_map_eval (unitInternalHom a) g
  rw [unitInternalHom_eval, unitInternalHom_eval] at h
  change F.map b ▷ (𝟙_ D) ≫ (ρ_ (F.obj (R.obj V))).hom ≫ a.counit.app V =
    ((ρ_ (F.obj (R.obj U))).hom ≫ a.counit.app U) ≫ g at h
  rw [rightUnitor_naturality_assoc, Category.assoc] at h
  change b = R.map g
  apply (a.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  exact ((cancel_epi (ρ_ _).hom).mp h).trans (a.counit.naturality g).symm

variable [RightRigidCategory C]

/-- The projection formula as a natural isomorphism in `X`. -/
def projectionNatIso (V : D) : tensorRight (R.obj V) ≅ F ⋙ tensorRight V ⋙ R := by
  letI := leftAction F
  let h := unitInternalHom a
  letI := ModuleInternalHom.lax h
  refine NatIso.ofComponents (fun X => ModuleInternalHom.lineator h X V) ?_
  intro X Y f
  have eq := Functor.LaxLeftLinear.μₗ_naturality_left (ModuleInternalHom.functor h) f V
  rw [unitInternalHom_map a] at eq
  exact eq

/-- In particular, the composite is tensoring by the induced unit. -/
def inducedTensorNatIso : tensorRight (R.obj (𝟙_ D)) ≅ F ⋙ R :=
  projectionNatIso a (𝟙_ D) ≪≫ NatIso.ofComponents (fun X => R.mapIso (ρ_ (F.obj X))) (by
    intro X Y f
    change R.map (F.map f ▷ (𝟙_ D)) ≫ R.map (ρ_ _).hom = R.map (ρ_ _).hom ≫ R.map (F.map f)
    rw [← R.map_comp, ← R.map_comp, rightUnitor_naturality])

end CatLib.TensorFunctor
