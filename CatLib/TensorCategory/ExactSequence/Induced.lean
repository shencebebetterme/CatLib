/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:31:02 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Fiber
public import CatLib.TensorCategory.ExactSequence.UnitPairing
public import CatLib.CategoryTheory.Abelian.RepresentedCoend
public import CatLib.CategoryTheory.Abelian.BasicFiber
public import CatLib.TensorCategory.CoendReconstruction.HopfClassification

/-! # The induced Hopf algebra of an exact sequence -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace TensorExactSequence
open MatrixCoefficient UnitHom.Small
universe u
variable (k : Type u) [Field k] {B : Type (u+1)} {C D : Type*} [Category.{u} B] [Category* C] [Category* D]
    [FiniteTensorCategory k B] [TensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)

local notation "W" => fiber k (i := i) (F := F)

def kernelPair : RigidFiberPair k :=
  let _ := FiniteAbelianCategory.essentiallySmall k B
  let _ := s.fiberMonoidal k
  { C := B, F := W, fiber := s.isFiber k }

/-- The Hopf algebra reconstructed from the kernel and its canonical fiber functor. -/
abbrev induced : BijectiveHopfAlgebra k := (s.kernelPair k).coendHopf

/-- The equivalence intertwines the two fiber functors monoidally. -/
theorem kernel_comodules :
    letI := s.fiberMonoidal k
    FiberEquivalent k (W) (FiniteRightComodule.forget k (s.induced k).val) := by
  let := s.fiberMonoidal k
  exact FiberEquivalent.symm (RigidFiberPair.comodules_coendHopf (s.kernelPair k))

/-- Evaluate a matrix coefficient at the free object on the unit. -/
def inducedEquiv {P : B} (u : 𝟙_ D ⟶ F.obj (i.obj P))
    (h : ∀ X : B, Function.Bijective (fun f : P ⟶ X => u ≫ F.map (i.map f))) :
    Module.Dual k ((W).obj P) ≃ₗ[k] (s.induced k).val := by
  let : HasCoend (bifunctor (W)) := (s.kernelPair k).toRingFiberPair.coendExists
  apply represented (W) (P := P) (coord k _ u)
  intro X
  have eq : (fun f : P ⟶ X => ((W).map f).hom (coord k _ u)) =
      (coord k _) ∘ (fun f : P ⟶ X => u ≫ F.map (i.map f)) := by
    funext f
    exact map_coord k _ _
  rw [eq]
  exact (coord k _).bijective.comp (h X)

theorem induced_finite : FiniteDimensional k (s.induced k).val := by
  obtain ⟨P,u,h⟩ := s.representsUnit k
  let := s.full
  have bij (X : B) : Function.Bijective (fun f : P ⟶ X => u ≫ F.map (i.map f)) :=
    (h (i.obj X)).comp (Functor.FullyFaithful.ofFullyFaithful i).homEquiv.bijective
  let : Module.Finite k ((W).obj P) := UnitHom.Small.finite k _
  exact Module.Finite.of_surjective (s.inducedEquiv k u bij).toLinearMap
    (s.inducedEquiv k u bij).surjective

/-- Proposition 2.15 and §4.1. The underlying space of the reconstructed
Hopf algebra identifies with maps from T(1) to the unit. -/
def inducedHom {L : D ⥤ C} (a : L ⊣ F) :
    (s.induced k).val ≃ₗ[k] (a.toMonad.obj (𝟙_ D) ⟶ 𝟙_ D) := by
  let := s.full
  let t := (s.kernel _).mpr (s.normal.trivial_left k a)
  let P := t.choose
  let e : i.obj P ≅ L.obj (𝟙_ D) := t.choose_spec.some
  let w := a.homEquiv _ _ e.inv
  have bij (X : B) : Function.Bijective (fun f : P ⟶ X => w ≫ F.map (i.map f)) := by
    let E : (P ⟶ X) ≃ (𝟙_ D ⟶ F.obj (i.obj X)) :=
      (Functor.FullyFaithful.ofFullyFaithful i).homEquiv.trans <|
        e.homFromEquiv.trans (a.homEquiv _ _)
    have eq : (fun f : P ⟶ X => w ≫ F.map (i.map f)) = E :=
      funext fun f => (a.homEquiv_naturality_right e.inv (i.map f)).symm
    rw [eq]
    exact E.bijective
  exact (s.inducedEquiv k w bij).symm.trans <|
    (coord k (F.obj (i.obj P))).dualMap.trans <|
      (IsSumOfTensorUnits.dualEquiv k (s.trivial P)).symm.trans <|
        Linear.homCongr k (F.mapIso e) (Iso.refl _)

end TensorExactSequence
end CatLib
