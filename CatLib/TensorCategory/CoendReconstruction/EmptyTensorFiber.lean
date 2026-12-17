/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:09:06 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.ExteriorCoend
public import Mathlib.CategoryTheory.Category.ULift

/-! # The empty tensor product of fibers

The empty tuple has one endomorphism, its tensor product is the ground
field, and the coefficient of a vector and a covector is evaluation.
The index category is lifted so that adjoining another variable leaves
the universe of the category of tuples unchanged.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits Module Opposite
open scoped TensorProduct

universe u
abbrev EmptyTuple := ULift.{u+1} (Discrete (PUnit : Type u))

instance : Category.{u} EmptyTuple.{u} := CategoryTheory.uliftCategory _

variable (k : Type u) [Field k]
abbrev emptyFiber : EmptyTuple.{u} ⥤ ModuleCat.{u} k :=
  (Functor.const _).obj (ModuleCat.of k k)

/-- The scalar coefficient of the unit fiber. -/
def emptyCowedge : Cowedge (bifunctor (emptyFiber.{u} k)) :=
  Cowedge.mk (ModuleCat.of k k) (fun _ => ModuleCat.ofHom (TensorProduct.lift LinearMap.id)) (by
    intro X Y f
    exact ModuleCat.hom_ext (TensorProduct.ext' fun φ x => rfl))

theorem scalar_coefficient (φ : Dual k k) (x : k) :
    φ ⊗ₜ[k] x = (φ x) • ((LinearMap.id : Dual k k) ⊗ₜ[k] (1 : k)) := by
  have e : φ = (φ 1) • (LinearMap.id : Dual k k) := by
    apply LinearMap.ext_ring
    simp
  calc
    φ ⊗ₜ[k] x = ((φ 1) • (LinearMap.id : Dual k k)) ⊗ₜ[k] (x • (1 : k)) := by
      rw [← e, smul_eq_mul, mul_one]
    _ = ((φ 1) * x) • _ := TensorProduct.smul_tmul_smul _ _ _ _
    _ = (φ x) • _ := by
      congr 1
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- Evaluation exhibits the ground field as the coend for the empty product. -/
def emptyIsColimit : IsColimit (emptyCowedge.{u} k) := by
  let p : EmptyTuple.{u} := ⟨⟨PUnit.unit⟩⟩
  let t := (LinearMap.id : Dual k k) ⊗ₜ[k] (1 : k)
  refine Multicofork.IsColimit.mk _ (fun s => ModuleCat.ofHom
    (LinearMap.toSpanSingleton k s.pt ((s.π p).hom t))) ?_ ?_
  · rintro s ⟨⟨⟨⟩⟩⟩
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro φ x
    change (φ x) • (s.π p).hom t = (s.π p).hom (φ ⊗ₜ[k] x)
    rw [scalar_coefficient k φ x]
    exact ((s.π p).hom.map_smul (φ x) t).symm
  · intro s f hf
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    have eq := congrArg (fun m => ModuleCat.Hom.hom m t) (hf p)
    change f.hom (1 : k) = (s.π p).hom t at eq
    change f.hom (1 : k) = (1 : k) • (s.π p).hom t
    rwa [one_smul]

instance emptyHasCoend : HasCoend (bifunctor (emptyFiber.{u} k)) := ⟨⟨_, emptyIsColimit k⟩⟩

def emptyCoendEquiv : Coend (emptyFiber.{u} k) ≃ₗ[k] k :=
  (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (emptyIsColimit k)).toLinearEquiv

theorem emptyCoendEquiv_coeff (p : EmptyTuple.{u}) (φ : Dual k k) (x : k) :
    emptyCoendEquiv k (coeff (emptyFiber k) p φ x) = φ x := by
  let i := IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (emptyIsColimit.{u} k)
  have e : coend.ι _ p ≫ i.hom = (emptyCowedge k).π p := (colimit.isColimit _).fac (emptyCowedge k) (.right p)
  exact congrArg (fun m => ModuleCat.Hom.hom m (φ ⊗ₜ[k] x)) e

end CatLib.MatrixCoefficient
