/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:14:03 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Coadjoint
public import CatLib.CategoryTheory.Homological.Relative.ChangePair
public import CatLib.CategoryTheory.Homological.Relative.SemisimpleTarget

/-! # Relative projectives for the Drinfeld double

Induction is the free central object (GHS Proposition 4.7), and the
dual restriction of the induced object is a free module.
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
local notation "A" => ReverseDual k H
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
local notation "C" => FiniteModuleRep k H
local notation "X₀" => RelativeCenter (𝟭 (FiniteModuleRep k H))
local notation "Y₀" => FiniteModuleRep k (reconstructed k H)
local notation "Z₀" => FiniteModuleRep k (ReverseDual k H)
local notation "U" => forgetFinite k H
local notation "P" => finiteRelative k (forgetFinite k H)
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "V" => FiniteModuleRep.restrict k (ofAlgebra k H)
local notation "W" => FiniteModuleRep.restrict k (ofReverse k H)
local notation "Y" => Bar.centralPush (forgetFinite k H)
local notation "F" => CategoryTheory.Equivalence.functor (doubleEquivalence k H)
local notation "N" => CategoryTheory.Equivalence.functor (moduleEquivalence k H)
local notation "M" => RelativeCenter (forgetFinite k H)
local notation "G" => dualModule k H
local notation "L" => freeFinite k (A)
local notation "a" => freeFiniteAdjunction k (A)
local notation "b" => Sigma.snd (cofreeAdjunction k H)
local notation "ι₀" => ofAlgebra k H
local notation "j₀" => ofReverse k H
local notation "Z" => CategoryTheory.Functor.obj (HopfDouble.Relative.free (T))
local notation "η₀" => HopfDouble.Relative.unit (T)
local notation "ρ₀" => fun X => FiniteModuleRep.ρ (CategoryTheory.Functor.obj (F) (Z X))
local notation "c" => coadjointIso k H

/-- Free central objects viewed as modules for the double. -/
abbrev inductionFunctor : C ⥤ (Y₀) := (T).free ⋙ (F)

/-- The functor is left adjoint to restriction to H. -/
def inductionAdjunction : inductionFunctor k H ⊣ (V) :=
  CatLib.Bar.transportedAdjunction (T).adjunction (F) (doubleForget k H)

/-- GHS Corollary 4.8. The summand is taken in representations of the double. -/
theorem relativeProjective_iff (X : Y₀) :
    IsProjectiveRelativeTo (V) X ↔ ∃ S : C,
      Nonempty (Retract X ((inductionFunctor k H).obj S)) :=
  IsProjectiveRelativeTo.iff_retract_free (inductionAdjunction k H)

theorem relativeProjective_dual (X : Y₀) (h : IsProjectiveRelativeTo (V) X) :
    IsProjectiveRelativeTo (forgetFinite k (A)) ((W).obj X) := by
  obtain ⟨S, ⟨r⟩⟩ := (relativeProjective_iff k H X).mp h
  exact ((CatLib.Bar.projective_free (a) ((U).obj S)).of_iso
    (freeDualIso k H S)).of_retract (r.map (W))

/-- GHS Corollary 4.9. Projectivity for the resolvent pair implies
ordinary projectivity after restriction to the dual algebra. -/
theorem projective_dual (X : Y₀) (h : IsProjectiveRelativeTo (V) X) :
    Projective ((W).obj X) :=
  (IsProjectiveRelativeTo.iff_projective («U» := forgetFinite k (A))
    (projective_of_semisimple (FiniteVectorSpaces.semisimple k))).mp
      (relativeProjective_dual k H X h)

end CatLib.DavydovYetter.Hopf
