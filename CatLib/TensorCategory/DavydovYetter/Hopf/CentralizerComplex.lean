/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:21:12 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.ScalarDifferential
public import CatLib.CategoryTheory.Homological.Bar.LiftedIso

/-! # The centralizer subcomplex of the Cartier complex (FGS (65)–(67))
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
open YetterDrinfeld
local notation "Z" => RelativeCenter (𝟭 (FiniteModuleRep k H))
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "P" => finiteRelative k (forgetFinite k H)
local notation "R₁" => RelativeCenter (forgetFinite k H)
local notation "J₁" => 𝟙_ (Z)
local notation "J₂" => 𝟙_ (R₁)
local notation "B" => powerAlgebra k H
local notation "C₀" => fun n => Subalgebra.centralizer k (Set.range (diagonal k H n))
local notation "I" => Bar.complex k (T) (J₁) (J₁)
local notation "II" => Bar.complex k (P) (J₂) (J₂)
local notation "B₀" => fun m => ModuleCat.of k (B m)
local notation "d₁" => Bar.d k (T) (J₁) (J₁)
local notation "d₂" => Bar.d k (P) (J₂) (J₂)
local notation "Δ₀" => powerDelta k H
local notation "M₁" => fun n => ModuleCat.of k (C₀ n)
variable (n : ℕ)

/-- The full coboundary (66). -/
def cartierD : B₀ n ⟶ B₀ (n+1) := ModuleCat.ofHom (Δ₀ n)

/-- Restrict the very same formula to the centralizers. -/
def centralizerD : M₁ n ⟶ M₁ (n+1) :=
  ModuleCat.ofHom (((Δ₀ n).comp (C₀ n).val.toLinearMap).codRestrict
    (C₀ (n+1)).toSubmodule (centralizer_mem k H n))

theorem centralizer_square : centralizerD k H n ≫ centralizerD k H (n+1) = 0 := by
  ext x : 2
  exact Subtype.ext (powerDelta_square k H n x.val)

theorem cartier_square : cartierD k H n ≫ cartierD k H (n+1) = 0 := by
  ext x : 2
  exact powerDelta_square k H n x

/-- The complex of (65). -/
abbrev centralizerComplex : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of (M₁) (centralizerD k H) (centralizer_square k H)

/-- The complex of (67). -/
abbrev cartierComplex : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of (B₀) (cartierD k H) (cartier_square k H)

/-- FGS (65) as a chain isomorphism in every degree. -/
def centralizerIso :
    I ≅ ((ModuleCat.uliftFunctor.{u+1,u} k).mapHomologicalComplex _).obj (centralizerComplex k H) :=
  CochainOf.liftedIso (centralizerD k H) (centralizer_square k H) (d₁) (Bar.square k (T) (J₁) (J₁))
    (centralizerEquiv k H) (fun i x => Subtype.ext (centralizerEquiv_d k H i x))

/-- FGS (67) as a chain isomorphism in every degree. -/
def cartierIso :
    II ≅ ((ModuleCat.uliftFunctor.{u+1,u} k).mapHomologicalComplex _).obj (cartierComplex k H) :=
  CochainOf.liftedIso (cartierD k H) (cartier_square k H) (d₂) (Bar.square k (P) (J₂) (J₂))
    (fiberTensors k H) (fiberTensors_d k H)

/-- The literal inclusion of subalgebras, as a cochain map. -/
def cartierInclusion : centralizerComplex k H ⟶ cartierComplex k H where
  f i := ModuleCat.ofHom (C₀ i).val.toLinearMap
  comm' i j h := by
    change i + 1 = j at h
    subst j
    rw [CochainOf.d_eq, CochainOf.d_eq]
    rfl

theorem cartierInclusion_injective : Function.Injective ((cartierInclusion k H).f n) :=
  Subtype.val_injective

end CatLib.DavydovYetter.Hopf
