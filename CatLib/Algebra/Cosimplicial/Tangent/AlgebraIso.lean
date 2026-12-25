/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:18:26 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.Graded
public import CatLib.Algebra.Cosimplicial.GroupIso


/-! # Changes of coordinates for cosimplicial algebras and cup products
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable (E : CosimplicialObject (AlgCat.{u} R)) (B : CosimplicialObject (AlgCat.{v} R))

/-- A comparison between cosimplicial algebras across universes. -/
structure AlgebraIso where
  app (I : SimplexCategory) : E.obj I ≃ₐ[R] B.obj I
  natural {I J : SimplexCategory} (f : I ⟶ J) (x : E.obj I) :
    B.map f (app I x) = app J (E.map f x)

namespace AlgebraIso
variable {E B} (e : AlgebraIso E B) {m n k : ℕ}

def symm : AlgebraIso B E where
  app I := (e.app I).symm
  natural f x := by
    apply (e.app _).injective
    rw [← e.natural, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

def group : GroupIso (units E) (units B) where
  app I := Units.mapEquiv (e.app I).toMulEquiv
  natural f x := Units.ext (e.natural f x.val)

include e in
theorem commutative (h : CommutativeTo n E) : CommutativeTo n B := by
  intro I J f g p x y
  obtain ⟨a,rfl⟩ := (e.app I).surjective x
  obtain ⟨b,rfl⟩ := (e.app I).surjective y
  rw [e.natural, e.natural]
  exact (h f g p a b).map (e.app J)

theorem differential (x : E.obj ⦋n⦌) : d B n (e.app _ x) = e.app _ (d E n x) := by
  rw [d_apply, d_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, CosimplicialObject.δ, e.natural]
  rfl

theorem product (p : m+n=k) (x : E.obj ⦋m⦌) (y : E.obj ⦋n⦌) :
    cup B p (e.app _ x) (e.app _ y) = e.app _ (cup E p x y) := by
  rw [cup_apply, cup_apply, map_mul, e.natural, e.natural]

def cycles (n : ℕ) : Z E n ≃ₗ[R] Z B n :=
  LinearEquiv.ofSubmodules (e.app _).toLinearEquiv _ _ (by
    ext y
    obtain ⟨x,rfl⟩ := (e.app _).surjective y
    change (e.app _).toLinearEquiv x ∈ _ ↔ _
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
      LinearMap.mem_ker, e.differential, map_eq_zero_iff _ (e.app _).injective])

theorem cycles_val (x : Z E n) : (e.cycles n x).val = e.app _ x.val := rfl

end AlgebraIso

end CatLib.Cosimplicial.Tangent
