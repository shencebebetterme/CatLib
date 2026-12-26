/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:24:57 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.FiberValues
public import CatLib.TensorCategory.DavydovYetter.Hopf.CartierInjection

/-! # The GHS and FGS inclusions agree as maps of complexes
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
local notation "c" => Bar.comparison k (T)
local notation "J₁" => 𝟙_ (Z)
local notation "J₂" => 𝟙_ (R₁)
local notation "C₁" => Bar.term k (J₁) (J₁)
local notation "c₂" => fun n => Bar.comparison k (P) n (J₂) (J₂)
local notation "a₀" => Sigma.snd (cofreeAdjunction k H)
local notation "u₀" => Bar.pushUnit (U)
local notation "Y₁" => CategoryTheory.Functor.obj (Y)
local notation "p" => CatLib.Bar.power (Comonad.toFunctor (K))
variable (n : ℕ)

/-- In coordinates the morphism of GHS Remark 4.14 is precisely the
inclusion in FGS Remark 5.3. -/
theorem fiberTensors_forget (f : C₁ n) :
    fiberTensors k H n ((forgetCochains k H).f n f) = (centralizerEquiv k H n f).val := by
  obtain ⟨g, rfl⟩ := (c n (J₁) (J₁)).surjective f
  have eq : (forgetCochains k H).f n (c n (J₁) (J₁) g) =
      c₂ n ((p (n+1)).map (u₀).inv ≫ fiberBar k H n (J₁) g) :=
    Bar.fiberInclusion_comparison (a₀) k (T) (P) n g
  rw [eq, fiberTensors_apply, centralizerEquiv_apply, psiMap_comparison]
  apply congrArg (powerCoordinates k H n)
  refine ((p₀).value_map n (Y₁ (J₁)) (J₂) (u₀).inv (fiberBar k H n (J₁) g) (1 : k)).trans ?_
  exact LinearMap.congr_fun (fiberBar_value k H n (J₁) g) (1 : k)

theorem cartierComparison :
    forgetCochains k H ≫ (cartierIso k H).hom =
      (centralizerIso k H).hom ≫
        ((ModuleCat.uliftFunctor.{u+1,u} k).mapHomologicalComplex _).map
          (cartierInclusion k H) := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  exact congrArg ULift.up (fiberTensors_forget k H i f)

end CatLib.DavydovYetter.Hopf
