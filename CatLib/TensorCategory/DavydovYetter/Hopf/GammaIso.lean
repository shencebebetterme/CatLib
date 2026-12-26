/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:59:05 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.GammaComparison
public import CatLib.TensorCategory.DavydovYetter.YonedaProduct

/-! # The complex comparison with the bar resolution of double modules
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "V" => FiniteModuleRep.restrict k (ofAlgebra k H)
local notation "F" => CategoryTheory.Equivalence.functor (doubleEquivalence k H)
attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear
local notation "Ind" => inductionFunctor k H
local notation "G" => (V) ⋙ (Ind)
local notation "a" => inductionAdjunction k H
local notation "R" => CatLib.Bar.term (G)
local notation "D₀" => CategoryTheory.Functor.obj (F)
variable (X W : RelativeCenter (𝟭 (FiniteModuleRep k H)))
local notation "P" => fun A => doubleResolution k H (D₀ A)
local notation "CY" => fun A B n => Augmented.cocycles (P A) k (D₀ B) n
local notation "Ext" => fun A B n => CatLib.Bar.relativeExt (a) (D₀ A) k (D₀ B) n
local notation "Coh" => fun A B n => HomologicalComplex.homology (Bar.complex k (T) A B) n
variable (n : ℕ)

theorem gamma_symm_d (f : R (n+1) (D₀ X) ⟶ D₀ W) :
    Bar.d k (T) X W n ((gamma k H X W n).symm f) =
      (gamma k H X W (n+1)).symm (CatLib.Bar.d (a).counit (n+1) (D₀ X) ≫ f) := by
  apply (gamma k H X W (n+1)).injective
  rw [gamma_d, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- The complex isomorphism in FGS (70), with the double modules
given by their central objects. -/
def gammaIso :
    ((ModuleCat.uliftFunctor.{u+1,u} k).mapHomologicalComplex _).obj
      ((P X).complex k (D₀ W)) ≅ Bar.complex k (T) X W :=
  CochainTransport.mapOfIso ((P X).differential k (D₀ W)) ((P X).differential_sq k (D₀ W))
    (ModuleCat.uliftFunctor.{u+1,u} k) ≪≫
    HomologicalComplex.Hom.isoOfComponents (fun i =>
      ModuleTransport.component.{u+1,u} (X := (P X).cochains k (D₀ W) i)
        (Y := Bar.term k X W i) (gamma k H X W i).symm) (by
        intro i j h
        change i+1 = j at h
        subst j
        simp only [Bar.complex, ModuleTransport.complex, CochainComplex.of_d]
        ext f : 2
        exact gamma_symm_d k H X W i f.down)

theorem gamma_cycle_iff (f : Bar.term k X W n) :
    gamma k H X W n f ∈ CY X W n ↔ f ∈ Bar.cycles k (T) X W n := by
  change CatLib.Bar.d (a).counit (n+1) (D₀ X) ≫ gamma k H X W n f = 0 ↔ Bar.d k (T) X W n f = 0
  rw [← gamma_d]
  let e := gamma k H X W (n+1)
  have h : e 0 = 0 := e.toLinearMap.map_zero
  exact ⟨fun h₁ => e.injective (h₁.trans h.symm), fun h₁ => (congrArg e h₁).trans h⟩

def gammaCycle : Bar.cycles k (T) X W n ≃ₗ[k] CY X W n :=
  (gamma k H X W n).ofSubmodules _ _ (by
    ext f
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (gamma_cycle_iff k H X W n t).mpr ht
    · intro hf
      obtain ⟨t, rfl⟩ := (gamma k H X W n).surjective f
      exact ⟨t, (gamma_cycle_iff k H X W n t).mp hf, rfl⟩)

/-- The relative Ext comparison (62) in the same coordinates. -/
def gammaClass : Ext X W n ≃ₗ[k] Coh X W n :=
  (ModuleTransport.liftHomologyEquiv.{u+1,u} ((P X).complex k (D₀ W)) n).trans
    (HomologicalComplex.homologyMapIso (gammaIso k H X W) n).toLinearEquiv

theorem gammaClass_classOf (g : CY X W n) :
    gammaClass k H X W n ((P X).classOf k (D₀ W) n g) =
      Bar.classOf k (T) X W n ((gammaCycle k H X W n).symm g) :=
  CochainOf.lifted_classOf _ ((P X).differential_sq k (D₀ W)) _ (Bar.square k (T) X W)
    (gammaIso k H X W).hom n g ((gammaCycle k H X W n).symm g) rfl

end CatLib.DavydovYetter.Hopf
