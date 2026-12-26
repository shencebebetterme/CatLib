/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:11:59 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.FromExtensions
public import CatLib.TensorCategory.DavydovYetter.Hopf.PathTensor

/-! # Explicit natural cocycles from allowable double-module extensions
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
local notation "a" => inductionAdjunction k H
local notation "D₀" => CategoryTheory.Functor.obj (F)
variable (X W : RelativeCenter (𝟭 (FiniteModuleRep k H)))
local notation "Coh" => fun A B n => HomologicalComplex.homology (Bar.complex k (T) A B) n
variable (n : ℕ)
local notation "S₀" => ExtensionPath (V) (D₀ W) (D₀ X) n

/-- The tensor computed by (73) is the value of the natural cocycle (72)
on the regular representations. -/
theorem pathCycle_formula (S : S₀) :
    psiMap k H X W (n+1) (pathCycle k H X W n S).val =
      pathTensor k H (D₀ X) (D₀ W) n S :=
  gamma_symm_apply k H X W (n+1) (S.factorCycle (a) k).val

/-- Every class in positive degree has a representative of this form. -/
theorem exists_pathCycle (x : Coh X W (n+1)) :
    ∃ S : S₀, Bar.classOf k (T) X W (n+1) (pathCycle k H X W n S) = x := by
  obtain ⟨y, rfl⟩ := (gammaClass k H X W (n+1)).surjective x
  obtain ⟨S, h⟩ := ExtensionPath.eta_surjective (a) k y
  exact ⟨S, (classOf_pathCycle k H X W n S).trans (congrArg (gammaClass k H X W (n+1)) h)⟩

end CatLib.DavydovYetter.Hopf
