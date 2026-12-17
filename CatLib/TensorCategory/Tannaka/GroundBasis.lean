/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:27:21 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.RebasedMatrices
public import CatLib.TensorCategory.Tannaka.GenericComparison
public import CatLib.AlgebraicGeometry.MatrixDescent.Closure

/-! # Rational bases for an extension-valued super fiber functor

The basis change is common to every arrow and to the tensor and parity
constraints. Only the source being essentially small is used to obtain
the generic comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka

open CategoryTheory MonoidalCategory Module Functor.LaxMonoidal
open Affine.MatrixDescent
set_option backward.isDefEq.respectTransparency false
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {C : Type*} [Category* C] [MonoidalCategory C] {F : C ⥤ ModuleCat.{u} K}
    [F.Monoidal] {z : TensorAut F}

/-- A matrix whose entries belong to the ground field. -/
def DefinedOver (k : Type u) [Field k] [Algebra k K] {m n : Type*} (M : Matrix m n K) :=
  ∀ i j, ∃ b : k, M i j = algebraMap k K b

/-- All structural maps have ground-field entries in these bases. -/
structure GroundBasis (k : Type u) [Field k] [Algebra k K] (F : C ⥤ ModuleCat.{u} K)
    [F.Monoidal] (z : TensorAut F) where
  d : C → ℕ
  basis : ∀ X, Basis (Fin (d X)) K (F.obj X)
  map : ∀ {X Y} (f : X ⟶ Y), DefinedOver k
    (LinearMap.toMatrix (basis X) (basis Y) (F.map f).hom)
  unit : DefinedOver k
    (LinearMap.toMatrix (Basis.singleton Unit K) (basis (𝟙_ C)) (ε F).hom)
  tensor : ∀ X Y, DefinedOver k
    (LinearMap.toMatrix ((basis X).tensorProduct (basis Y)) (basis (X ⊗ Y)) (μ F X Y).hom)
  parity : ∀ X, DefinedOver k
    (LinearMap.toMatrix (basis X) (basis X) (z.asIso.hom.hom.app X).hom)

open StructureMatrices

variable [IsAlgClosed k] [IsAlgClosed K] [NeZero (2 : K)] [Abelian C] [BraidedCategory C]
    [RightRigidCategory C] [Linear k C] [LocallyFinite k C] [Simple (𝟙_ C)]
    [EssentiallySmall.{u} C]

/-- An extension-valued super fiber functor over an algebraically closed
extension admits bases in which the functor and all its structure descend. -/
theorem IsSuperFiberFunctorOver.groundBasis (h : IsSuperFiberFunctorOver k F z) :
    Nonempty (GroundBasis k F z) := by
  obtain ⟨L,field,alg,σ,τ,inj,e,m,even⟩ := h.exists_evenIso_independent h
  let := h.finite
  let d (X : C) := finrank K (F.obj X)
  let b : ∀ X, Basis (Fin (d X)) K (F.obj X) := fun X => finBasis K (F.obj X)
  let S := {a : Arrow d K | a.Intertwines σ.toRingHom τ.toRingHom (StructureMatrices.compare b e)}
  obtain ⟨f,hf⟩ := ground_of_comparison σ τ inj S (StructureMatrices.compare b e) (fun _ ha => ha)
  refine ⟨⟨d,rebase b f,?_,?_,?_,?_⟩⟩
  · intro X Y u
    rw [arrow_rebase]
    exact hf _ (intertwines_arrow b e X Y _ (e.hom.naturality u))
  · rw [unit_rebase]
    exact hf _ (intertwines_unit b e)
  · intro X Y
    rw [tensor_rebase]
    exact hf _ (intertwines_tensor b e X Y)
  · intro X
    rw [arrow_rebase]
    exact hf _ (intertwines_arrow b e X X _ (even X))

end CatLib.Tannaka
