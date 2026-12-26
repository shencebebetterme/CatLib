/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:14:56 +08:00
-/
module

public import CatLib.QuantumTopology.AlgebraBraiding
public import CatLib.HopfAlgebra.DoubleCenter.InductionBraiding
public import CatLib.HopfAlgebra.DoubleCenter.InductionHopf
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Strict

/-! # Induction as a quasitriangular Hopf monad

The comparison for extension of scalars has a strict inverse. A universal
R-matrix on the target gives an invertible exchange on the monad. This
works for all bialgebra maps into a finite dimensional Hopf algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.InductionMonad
open CategoryTheory MonoidalCategory Hopf Bimonad HopfDouble
open scoped TensorProduct
universe u v
set_option backward.isDefEq.respectTransparency false
variable {k B : Type u} {A : Type v} [Field k] [Ring A] [Ring B] [HopfAlgebra k B]
  [FiniteDimensional k B]

section Bialgebra
variable [Bialgebra k A] (φ : A →ₐc[k] B)

@[instance_reducible] def bimonad : IsBimonad (FDRep.inductionMonad φ) :=
  letI := FDRep.inductionMonad_isHopfMonad φ
  ofOplax (FDRep.inductionMonad φ)

theorem fusion :
    letI := bimonad φ
    LeftFusionInvertible (FDRep.inductionMonad φ) ∧
      RightFusionInvertible (FDRep.inductionMonad φ) := by
  let := bimonad φ
  exact (isHopfMonad_iff_fusion _).mp (FDRep.inductionMonad_isHopfMonad φ)

def comparison : IsoCat (FDRep k B) (FDRep.inductionMonad φ).Algebra :=
  ⟨FDRep.comparisonFunctor φ, FDRep.algebraToRep φ, (FDRep.comparison_algebraToRep φ).symm,
    FDRep.algebraToRep_comparison φ⟩

theorem comparison_forget :
    (comparison φ).functor ⋙ (FDRep.inductionMonad φ).forget =
      FDRep.restrict (φ : A →ₐ[k] B) := rfl

variable {R : B ⊗[k] B} (hR : IsUniversalRMatrix k R)

def matrix (hR : IsUniversalRMatrix k R) :
    letI := bimonad φ; RMatrix (FDRep.inductionMonad φ) :=
  letI := FDRep.inductionMonad_isHopfMonad φ
  matrixOfModules (FDRep.algebraBraided (φ := φ) hR)

/-- An intertwining identity forces equality of the actions. -/
private theorem id_intertwiner {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {ρ σ : A →ₐ[k] Module.End k V}
    (f : (⟨V, ρ⟩ : FDRep k A) ⟶ (⟨V, σ⟩ : FDRep k A)) (h : f.1 = LinearMap.id) :
    IsIdentityMap f := by
  have he : ρ = σ := by
    ext a x
    have hx := f.2 a
    rw [h] at hx
    exact DFunLike.congr_fun hx x
  subst σ
  exact ⟨rfl, FDRep.hom_ext h⟩

private theorem id_algebra {C : Type*} [Category* C] {T : Monad C}
    {X Y : T.Algebra} (f : X ⟶ Y) (h : IsIdentityMap f.f) : IsIdentityMap f :=
  let ⟨e, w⟩ := h
  identity_of_separated (Cross.separated T) f e w

/-- The same comparison functor, with strictly identity constraints in CatLib. -/
theorem comparison_strict (hR : IsUniversalRMatrix k R) :
    letI := FDRep.braidedCategory hR; letI := bimonad φ; letI := (matrix φ hR).braiding
    ∃ _ : (comparison φ).functor.Braided, StrictMonoidal (comparison φ).functor := by
  let := FDRep.inductionMonad_isHopfMonad φ
  let := FDRep.braidedCategory hR
  apply matrixOfModules_strict (FDRep.algebraBraided (φ := φ) hR) (FDRep.comparisonFunctor φ)
  let := Monad.Algebra.monoidalCategory (T := FDRep.inductionMonad φ)
  let := FDRep.algebraBraided (φ := φ) hR
  obtain ⟨b, hu, ht⟩ := FDRep.exists_comparison_braided (φ := φ) hR
  exact ⟨b, id_algebra _ (id_intertwiner _ hu),
    fun U V => id_algebra _ (id_intertwiner _ (ht U V))⟩

end Bialgebra

section Hopf
variable [HopfAlgebra k A] (φ : A →ₐc[k] B)

theorem hopf [RigidCategory (FDRep k A)] :
    letI := bimonad φ; Bimonad.Hopf (FDRep.inductionMonad φ) := by
  let := bimonad φ
  exact (isHopfMonad_iff _).mp (FDRep.inductionMonad_isHopfMonad φ)

theorem matrix_app {R : B ⊗[k] B} (hR : IsUniversalRMatrix k R) (X Y : FDRep k A) :
    letI := bimonad φ
    (matrix φ hR).R.app X Y = FDRep.inducedRMatrix φ hR X Y := by
  let := FDRep.inductionMonad_isHopfMonad φ
  let r : Exchange (FDRep.inductionMonad φ) :=
    ⟨FDRep.inducedRMatrix φ hR, (FDRep.isRMatrix_inducedRMatrix φ hR).natural⟩
  have h := matrixOfModules_R (FDRep.algebraBraided hR) r (FDRep.algebraBraided_braiding hR)
  exact congrArg (fun a => a.app X Y) h

end Hopf
end CatLib.InductionMonad
