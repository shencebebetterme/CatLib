/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:23:16 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Reconstruction.Exact
public import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Reconstruction.Monoidal
public import CatLib.CategoryTheory.Abelian.FiniteWattsProjective

/-! # The bimodule comparison and projectivity of every algebra -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Fibre
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory
universe u v

open FiniteEilenbergWatts
variable (k R : Type u) [Field k] [Ring R] [Algebra k R] [FiniteDimensional k R]
    [IsNoetherianRing R]

@[instance_reducible] def bimoduleAbelian : Abelian (FiniteBimodule k R) := by
  let := finiteAbelian_fgModuleCat k R
  let := ProjectiveEvaluation.abelian k (FGModuleCat.{u} R) (FGModuleCat.{u} R)
  let e := evaluationEquivalence k R
  let : HasFiniteProducts (FiniteBimodule k R) :=
    ⟨fun _ => CategoryTheory.Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  exact abelianOfEquivalence e.inverse

theorem nonzero [Nontrivial R] : ¬ IsZero (𝟙_ (FiniteBimodule k R)) := by
  intro h
  exact one_ne_zero (show (1 : R) = 0 from congrArg
    (fun f : 𝟙_ (FiniteBimodule k R) ⟶ 𝟙_ (FiniteBimodule k R) => f.hom.hom.hom (1 : R))
    ((IsZero.iff_id_eq_zero _).mp h))

variable {k R} {C : Type*} [Category.{u} C] [FiniteTensorCategory k C]
    (U : C ⥤ FiniteBimodule k R) [U.Monoidal]

theorem image_projective (X : C) {M : FiniteBimodule k R} (e : M ≅ U.obj X) : Biproj M := by
  let := mapExactPairing U X (Xᘁ)
  let := mapExactPairing U (ᘁX) X
  let : HasRightDual M := @HasRightDual.mk _ _ _ _ (U.obj (Xᘁ)) (exactPairingCongrLeft e)
  let : HasLeftDual M := @HasLeftDual.mk _ _ _ _ (U.obj (ᘁX)) (exactPairingCongrRight e)
  exact biproj M

attribute [local instance] bimoduleAbelian

variable [Nontrivial R] [U.Additive] [U.Linear k] [PreservesFiniteLimits U]
    [PreservesFiniteColimits U]

theorem bimodules : ∃ (L : FiniteBimodule k R ⥤ C) (a : L ⊣ U),
    Reconstructs k U a ∧ ∀ M : a.toMonad.Algebra, Biproj M.A := by
  let := adjoint k U
  let a := CategoryTheory.Adjunction.ofIsRightAdjoint U
  have p := reconstructs k U (nonzero k R) a
  refine ⟨_,a,p,fun M => ?_⟩
  obtain ⟨X,⟨e⟩⟩ := p.2.2.2.2.2 M
  exact image_projective U X e

end CatLib.Bimonad.Fibre
