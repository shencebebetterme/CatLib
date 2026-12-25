/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:43:56 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Parity
public import CatLib.CategoryTheory.Homological.Bar.Class
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex


/-! # The additive cochain complex of a cosimplicial algebra

Davydov, [*Twisting of monoidal structures*](https://arxiv.org/abs/q-alg/9703001),
§5. Use Mathlib's alternating coface complex over the ground ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

open AlgebraicTopology

variable (E : CosimplicialObject (AlgCat.{u} R)) (n : ℕ)

/-- Forget multiplication degreewise. -/
abbrev modules := E ⋙ forget₂ (AlgCat R) (ModuleCat R)

/-- The ordinary cochain complex. -/
abbrev complex := AlternatingCofaceMapComplex.obj (modules E)

/-- The tangent differential. -/
def d : E.obj ⦋n⦌ →ₗ[R] E.obj ⦋n+1⦌ :=
  (AlternatingCofaceMapComplex.objD (modules E) n).hom

theorem d_apply (x : E.obj ⦋n⦌) :
    d E n x = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • E.δ i x := by
  simp only [d, AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_smul]
  erw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  erw [LinearMap.smul_apply]
  rfl

@[simp] theorem d_d (x : E.obj ⦋n⦌) : d E (n+1) (d E n x) = 0 :=
  CategoryTheory.congr_fun (AlternatingCofaceMapComplex.d_squared (modules E) n) x

/-- Additive cocycles. -/
abbrev Z := LinearMap.ker (d E n)

/-- Cohomology of the alternating coface complex. -/
abbrev H := (complex E).homology n

/-- Pass to cohomology. -/
def cls : Z E n →ₗ[R] H E n :=
  CochainOf.classOf (AlternatingCofaceMapComplex.objD (modules E))
    (AlternatingCofaceMapComplex.d_squared (modules E)) n

theorem cls_surjective : Function.Surjective (cls E n) :=
  CochainOf.classOf_surjective _ _ _

theorem cls_zero (x : Z E 0) : cls E 0 x = 0 ↔ x.val = 0 :=
  CochainOf.zero_classOf_eq_zero _ (AlternatingCofaceMapComplex.d_squared (modules E)) _

theorem cls_succ (x : Z E (n+1)) :
    cls E (n+1) x = 0 ↔ ∃ b : E.obj ⦋n⦌, d E n b = x.val :=
  CochainOf.succ_classOf_eq_zero _ (AlternatingCofaceMapComplex.d_squared (modules E)) _ _

theorem cls_eq (x y : Z E (n+1)) :
    cls E (n+1) x = cls E (n+1) y ↔ ∃ b : E.obj ⦋n⦌, d E n b = y.val - x.val := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, cls_succ]
  rfl

/-- Sum the indicated faces. -/
def sum (is : List (Fin (n+2))) (x : E.obj ⦋n⦌) : E.obj ⦋n+1⦌ :=
  (is.map fun i => E.δ i x).sum

theorem d_eq (x : E.obj ⦋n⦌) :
    d E n x = sum E n (evens n) x - sum E n (odds n) x := by
  let f (i : Fin (n+2)) := E.δ i x
  have he : (evens n).toFinset = {i ∈ (Finset.univ : Finset (Fin (n+2))) | Even i.val} := by
    ext i
    simp [mem_evens, Nat.even_iff]
  have ho : (odds n).toFinset = {i ∈ (Finset.univ : Finset (Fin (n+2))) | ¬Even i.val} := by
    ext i
    simp only [List.mem_toFinset, mem_odds, Finset.mem_filter_univ, Nat.even_iff]
    omega
  unfold sum
  rw [d_apply, ← List.sum_toFinset f (nodup_evens _), ← List.sum_toFinset f (nodup_odds _), he, ho]
  have sign (i : Fin (n+2)) : (-1 : ℤ)^i.val • E.δ i x =
      if Even i.val then f i else -(f i) := by
    rw [neg_one_pow_eq_ite]
    split <;> simp [f]
  simp only [sign, Finset.sum_ite, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem d_zero (x : E.obj ⦋0⦌) : d E 0 x = E.δ 0 x - E.δ 1 x := by
  rw [d_eq]
  change E.δ (n := 0) 0 x + 0 - (E.δ 1 x + 0) = _
  simp

theorem d_one (x : E.obj ⦋1⦌) : d E 1 x = E.δ 0 x + E.δ 2 x - E.δ 1 x := by
  rw [d_eq]
  change E.δ (n := 1) 0 x + (E.δ 2 x + 0) - (E.δ 1 x + 0) = _
  simp

end CatLib.Cosimplicial.Tangent
