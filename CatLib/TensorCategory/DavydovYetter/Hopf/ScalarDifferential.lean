/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:19:09 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.CartierScalar
public import CatLib.TensorCategory.DavydovYetter.Hopf.ScalarEquiv

/-! # The two scalar comparisons intertwine the Cartier coboundary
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
local notation "U" => forgetFinite k H
local notation "Z" => RelativeCenter (𝟭 (FiniteModuleRep k H))
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "P" => finiteRelative k (forgetFinite k H)
local notation "K" => Bar.comonad (P)
local notation "Y" => Bar.centralPush (forgetFinite k H)
local notation "R₁" => RelativeCenter (forgetFinite k H)
local notation "p₀" => fiberTest k H
local notation "δ₀" => fun X => coefficient k H (CategoryTheory.Functor.obj (Y) X)
local notation "J₁" => 𝟙_ (Z)
local notation "J₂" => 𝟙_ (R₁)
local notation "B" => powerAlgebra k H
local notation "C₀" => fun n => Subalgebra.centralizer k (Set.range (diagonal k H n))
local notation "C₁" => Bar.term k (J₁) (J₁)
local notation "C₂" => Bar.term k (J₂) (J₂)
local notation "c₁" => TensorProduct.mk k H k (1 : H)
local notation "d₁" => Bar.d k (T) (J₁) (J₁)
local notation "d₂" => Bar.d k (P) (J₂) (J₂)
local notation "c₂" => fun n => Bar.comparison k (P) n (J₂) (J₂)
local notation "Δ₀" => powerDelta k H
variable (n : ℕ)

theorem identity_unit_coaction : δ₀ (J₁) = c₁ := by
  apply LinearMap.ext
  intro x
  let i := (Bar.pushUnit (U)).hom
  have q := (comm_iff k H i.f).mp i.comm x
  change (LinearMap.id : k →ₗ[k] k).lTensor H (δ₀ (J₁) x) =
    coefficient k H (J₂) x at q
  rw [LinearMap.lTensor_id, LinearMap.id_apply, coefficient_unit] at q
  exact q

theorem fiber_unit_coaction : ((p₀).coaction (J₂)).coact = c₁ :=
  LinearMap.ext (coefficient_unit k H)

/-- Formula (66) preserves the subspace of centralizers. -/
theorem centralizerEquiv_d (f : C₁ n) :
    (centralizerEquiv k H (n+1) (d₁ n f)).val =
      Δ₀ n (centralizerEquiv k H n f).val := by
  rw [centralizerEquiv_apply, centralizerEquiv_apply, psiMap_d, identity_unit_coaction]
  exact (powerDelta_apply k H n _).symm

/-- The same differential on all of the tensor power. -/
theorem fiberTensors_d (f : C₂ n) :
    fiberTensors k H (n+1) (d₂ n f) = Δ₀ n (fiberTensors k H n f) := by
  obtain ⟨g, rfl⟩ := (c₂ n).surjective f
  have e : d₂ n (c₂ n g) = c₂ (n+1) (CatLib.Bar.d (K).ε (n+1) (J₂) ≫ g) :=
    congrArg (fun z => c₂ (n+1) (CatLib.Bar.d (K).ε (n+1) (J₂) ≫ z))
      ((c₂ n).symm_apply_apply g)
  rw [e, fiberTensors_apply, fiberTensors_apply]
  erw [(p₀).value_d n (J₂) (J₂) g]
  refine (congrArg (fun (p : k →ₗ[k] (H ⊗[k] k)) => powerCoordinates k H (n+1)
    (cartier H (ModuleCat.of k k) (ModuleCat.of k k) p p n ((p₀).value n (J₂) (J₂) g) (1 : k)))
    (fiber_unit_coaction k H)).trans ?_
  exact (powerDelta_apply k H n _).symm

theorem centralizer_mem (x : C₀ n) : Δ₀ n x.val ∈ C₀ (n+1) := by
  obtain ⟨f, rfl⟩ := (centralizerEquiv k H n).surjective x
  rw [← centralizerEquiv_d]
  exact Subtype.property _

theorem powerDelta_square (x : B n) : Δ₀ (n+1) (Δ₀ n x) = 0 := by
  obtain ⟨f, rfl⟩ := (fiberTensors k H n).surjective x
  rw [← fiberTensors_d, ← fiberTensors_d]
  have eq : d₂ (n+1) (d₂ n f) = 0 :=
    congrArg (fun u : C₂ n ⟶ C₂ (n+2) => u f) (Bar.square k (P) (J₂) (J₂) n)
  rw [eq, map_zero]

end CatLib.DavydovYetter.Hopf
