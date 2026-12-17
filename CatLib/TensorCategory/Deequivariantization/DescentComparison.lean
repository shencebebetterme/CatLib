/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:22:34 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.FreeBaseChange
public import CatLib.TensorCategory.Deequivariantization.ComparisonMonoidal

/-!
# Base change commutes with equivariant descent

A tensor functor `F : C ⥤ D` with a translation-compatible central
identification `B ≅ F(A)` induces `F_* : C_A ⥤ D_B`. The comparison
`F(X) ⊗ B ≅ F(X ⊗ A)` is equivariant for the two semilinear actions
and gives a monoidal natural isomorphism of functors into `(D_B)ᴳ`.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralMonObj.BaseChange
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction GaloisAlgebra
open Functor.LaxMonoidal
open scoped CentralMonObj MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C D G : Type*} [Group G] [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {A : Mon C} {B : Mon D} [CentralMonObj A.X] [CentralMonObj B.X]
  (e : BaseChange F A B) (ρ : G →* End A) (σ : G →* End B) (h : e.Intertwines ρ σ)

/-- Restriction along `B ≅ F(A)` as a functor with its translation lineators. -/
def equivariantFunctor :
    letI := action A ρ
    letI := action B σ
    ModuleFunctor (Discrete G) (RightModules A.X) (RightModules B.X) := by
  letI := action A ρ
  letI := action B σ
  exact { toFunctor := e.functor, linear := e.leftLinear ρ σ h }

/-- The induced functor `(C_A)ᴳ ⥤ (D_B)ᴳ` on semilinear modules. -/
abbrev onDescent : EquivariantModules A ρ ⥤ EquivariantModules B σ :=
  letI := action A ρ
  letI := action B σ
  EquivariantObject.mapFunctor (e.equivariantFunctor ρ σ h)

/-- Lifting the free-module isomorphism to the equivariantization uses
`σ(g) ≫ e = e ≫ F(ρ(g))` for each `g`. -/
def descentComparison :
    F ⋙ comparison B σ ≅ comparison A ρ ⋙ e.onDescent ρ σ h := by
  letI := action A ρ
  letI := action B σ
  refine NatIso.ofComponents (fun X => EquivariantObject.isoMk (e.freeIso X) ?_)
    (fun f => EquivariantObject.Hom.ext (e.freeComparison.hom.naturality f))
  intro g
  apply Monad.Algebra.Hom.ext
  change F.obj X ◁ actHom B σ g ≫ F.obj X ◁ e.algebra.hom.hom ≫ μ F X A.X =
    (F.obj X ◁ e.algebra.hom.hom ≫ μ F X A.X) ≫ 𝟙 _ ≫ F.map (X ◁ actHom A ρ g)
  rw [← whiskerLeft_comp_assoc, h, whiskerLeft_comp, Category.assoc, μ_natural_right,
    Category.id_comp, Category.assoc]

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [PreservesColimitsOfShape WalkingParallelPair F]
    [IsCentralAction A ρ] [IsCentralAction B σ]

/-- The tensor structure on `F_*ᴳ` is induced by base change on balanced products. -/
@[instance_reducible] def onDescentMonoidal :
    letI := action A ρ
    letI := action B σ
    letI := monoidalAction A ρ
    letI := monoidalAction B σ
    (e.onDescent ρ σ h).Monoidal := by
  letI := action A ρ
  letI := action B σ
  letI := monoidalAction A ρ
  letI := monoidalAction B σ
  letI : (e.equivariantFunctor ρ σ h).toFunctor.Monoidal := e.monoidal
  exact EquivariantObject.mapFunctorMonoidal (e.equivariantFunctor ρ σ h)
    (e.lineator_monoidal ρ σ h)

/-- The natural comparison between the two paths into `(D_B)ᴳ` preserves
the tensor unit and tensorators. -/
theorem descentComparison_monoidal :
    letI := action A ρ
    letI := action B σ
    letI := monoidalAction A ρ
    letI := monoidalAction B σ
    letI := comparisonMonoidal A ρ
    letI := comparisonMonoidal B σ
    letI := e.onDescentMonoidal ρ σ h
    (e.descentComparison ρ σ h).hom.IsMonoidal := by
  let := action A ρ
  let := action B σ
  let := monoidalAction A ρ
  let := monoidalAction B σ
  let := comparisonMonoidal A ρ
  let := comparisonMonoidal B σ
  let := e.onDescentMonoidal ρ σ h
  exact ⟨EquivariantObject.Hom.ext (NatTrans.IsMonoidal.unit (τ := e.freeComparison.hom)),
    fun X Y => EquivariantObject.Hom.ext
      (NatTrans.IsMonoidal.tensor (τ := e.freeComparison.hom) X Y)⟩

end CatLib.CentralMonObj.BaseChange
