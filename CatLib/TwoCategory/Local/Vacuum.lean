/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:51:40 +08:00
-/
module

public import CatLib.TwoCategory.Local.Rank
public import CatLib.TwoCategory.Strong

/-! # When are the loops finite-dimensional vector spaces?

The symmetric structure here is pulled back from the Müger center.
Only the endomorphism category of the distinguished object enters
this criterion. No connectedness of the local bicategory is assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.BraidedModCat
open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v u w t
open Limits
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type w) [Field k] (C : Type u) [Category.{v} C]
  [MultifusionCategory k C] [BraidedCategory C]

/-- Pull back the symmetric braiding of the Müger center along the
monoidal inverse of right translation. -/
@[instance_reducible] def regularSymmetric : SymmetricCategory (EndMonoidal (regular k C)) := by
  let e := regularLoops k C
  letI := e.inverseMonoidal
  exact SymmetricCategory.ofFullyFaithful e.inverse

variable [IsAlgClosed k] [CharZero k] (D : Type u) [Category.{v} D] [BraidedFusionCategory k D]

/-- Nondegeneracy forces every local endofunctor to split as a finite
direct sum of the identity local functor. -/
theorem sumOfIdentity (h : IsMugerNondegenerate D) (F : EndMonoidal (regular k D)) :
    IsSumOfTensorUnits F := by
  let s := (rankOne_iff k D).mpr h
  let : SimpleObject (regular k D) := (simple_regular_iff k D).mpr (FusionCategory.simpleUnit k)
  obtain ⟨n, V, hs, ⟨e⟩⟩ := semisimple (regular k D) (regular k D) F
  let (i : Fin n) : Simple (V i) := hs i
  have iso (i : Fin n) : Nonempty (V i ≅ 𝟙 (regular k D)) :=
    SimpleClass.of_eq_iff.mp (s.elim (SimpleClass.of (V i)) (SimpleClass.of (𝟙 (regular k D))))
  exact ⟨n, ⟨e ≪≫ biproduct.mapIso (fun i => (iso i).some)⟩⟩

/-- An explicit braided linear equivalence with vector spaces. -/
def loopsVec (h : IsMugerNondegenerate D) :
    letI := regularSymmetric k D
    LinearBraidedEquivalence k (EndMonoidal (regular k D)) (FGModuleCat.{w} k) := by
  letI := regularSymmetric k D
  letI : SimpleObject (regular k D) := (simple_regular_iff k D).mpr (FusionCategory.simpleUnit k)
  exact UnitHom.equivalenceSmall k (sumOfIdentity k D h)

/-- A plain equivalence of the loop category with vector spaces already
forces nondegeneracy. The converse gives the braided linear structure. -/
theorem loopsVec_iff :
    letI := regularSymmetric k D
    Nonempty (LinearBraidedEquivalence k (EndMonoidal (regular k D)) (FGModuleCat.{w} k)) ↔
      IsMugerNondegenerate D := by
  let := regularSymmetric k D
  refine ⟨fun ⟨e⟩ => (rankOne_iff k D).mp ?_, fun h => ⟨loopsVec k D h⟩⟩
  constructor
  intro i j
  apply (SimpleClass.equivOfEquivalence e.equiv).injective
  exact (FiniteVectorSpaces.simpleClass_eq_line k _).trans
    (FiniteVectorSpaces.simpleClass_eq_line k _).symm

end CatLib.TwoCategory.TwoVect.BraidedModCat
