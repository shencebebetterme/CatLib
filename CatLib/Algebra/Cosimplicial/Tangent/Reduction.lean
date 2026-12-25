/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:41:03 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.Space
public import CatLib.Algebra.Cosimplicial.Tangent.AlgebraIso


/-! # Reduction on automorphisms in arbitrary tensor coordinates

The deformation and its reduction may be represented by groups in
different universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {E : CosimplicialObject (AlgCat.{u} R)}
  {A : CosimplicialObject GrpCat.{v}} {B : CosimplicialObject GrpCat.{w}}
  (e : GroupIso (units (extend E)) A) (b : GroupIso (units E) B)
  {I J : SimplexCategory} {m n : ℕ}

/-- Change coordinates back to the two terms and keep the constant one. -/
def specialize (I : SimplexCategory) : A.obj I →* B.obj I :=
  (b.app I).toMonoidHom.comp ((reduce E).app I |>.hom.comp (e.app I).symm.toMonoidHom)

@[simp] theorem specialize_apply (x : (units (extend E)).obj I) :
    specialize e b I (e.app I x) = b.app I ((reduce E).app I x) := by
  change b.app I ((reduce E).app I ((e.app I).symm (e.app I x))) = _
  rw [MulEquiv.symm_apply_apply]

theorem specialize_natural (f : I ⟶ J) (x : A.obj I) :
    B.map f (specialize e b I x) = specialize e b J (A.map f x) := by
  obtain ⟨y,rfl⟩ := (e.app I).surjective x
  rw [specialize_apply, e.natural, specialize_apply, b.natural]
  exact congrArg (b.app J) (ConcreteCategory.congr_hom ((reduce E).naturality f) y).symm

theorem specialize_one_iff (x : (units (extend E)).obj I) :
    specialize e b I (e.app I x) = 1 ↔ (reduce E).app I x = 1 := by
  rw [specialize_apply, ← map_one (b.app I), (b.app I).injective.eq_iff]

/-- Cocycles in the actual group that specialize to the identity. -/
abbrev Deformation (n : ℕ) := {x : A.obj ⦋n⦌ // Cycle A x ∧ specialize e b _ x = 1}

def deformationEquiv (n : ℕ) : Infinitesimal E n ≃ Deformation e b n :=
  Equiv.subtypeEquiv (e.app _).toEquiv (fun x =>
    (and_congr (e.cycle_iff x) (specialize_one_iff e b x)).symm)

/-- First-order cocycles in tensor coordinates. -/
def expEquiv (n : ℕ) : Z E n ≃ Deformation e b n :=
  (cocycleEquiv E n).trans (deformationEquiv e b n)

theorem expEquiv_apply (x : Z E n) : (expEquiv e b n x).val = e.app _ (exp E x.val) := rfl

/-- Based gauge equivalence expressed using the given automorphisms. -/
def BasedAt (a c : Deformation e b (n+1)) : Prop :=
  ∃ u : A.obj ⦋n⦌, specialize e b _ u = 1 ∧
    product A (evens n) u * a.val = c.val * product A (odds n) u

theorem basedAt_iff (x y : Infinitesimal E (n+1)) :
    BasedAt e b (deformationEquiv e b _ x) (deformationEquiv e b _ y) ↔ Based E x y := by
  unfold BasedAt Based
  rw [(e.app _).surjective.exists]
  refine exists_congr fun c => and_congr (specialize_one_iff e b c) ?_
  change product A _ (e.app _ c) * e.app _ x.val =
    e.app _ y.val * product A _ (e.app _ c) ↔ _
  rw [e.product_eq, e.product_eq, ← map_mul, ← map_mul, (e.app _).injective.eq_iff]

end CatLib.Cosimplicial.Tangent
