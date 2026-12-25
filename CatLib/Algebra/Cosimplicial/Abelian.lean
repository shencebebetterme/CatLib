/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:38:06 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Quotient
public import CatLib.Algebra.Cosimplicial.Tangent.Complex

/-! # The ordinary cochain complex of a cosimplicial abelian group

Write the group law additively over the integers and use Mathlib's
alternating coface map complex. Its differential in multiplicative
notation is precisely the even product times the inverse odd product.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

namespace Abelian

open AlgebraicTopology Additive
variable (G : CosimplicialObject CommGrpCat.{u}) (n : ℕ)

abbrev group : CosimplicialObject GrpCat.{u} := G ⋙ forget₂ CommGrpCat GrpCat

theorem commutative : GroupCommutativeTo n (group G) := by
  intro I J f g _ x y
  exact mul_comm (show G.obj J from G.map f x) (show G.obj J from G.map g y)

/-- Change of notation as a functor to integer modules. -/
def additive : CommGrpCat.{u} ⥤ ModuleCat.{u} ℤ where
  obj M := ModuleCat.of ℤ (Additive M)
  map f := ModuleCat.ofHom (MonoidHom.toAdditive f.hom).toIntLinearMap
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

abbrev modules := G ⋙ additive

abbrev complex := AlternatingCofaceMapComplex.obj (modules G)

def d : Additive (G.obj ⦋n⦌) →ₗ[ℤ] Additive (G.obj ⦋n+1⦌) :=
  (AlternatingCofaceMapComplex.objD (modules G) n).hom

theorem d_apply (x : G.obj ⦋n⦌) :
    d G n (ofMul x) = ofMul (alternating (fun i => G.δ i x)) := by
  simp only [d, AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_smul]
  erw [LinearMap.sum_apply]
  rw [alternating, ofMul_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [LinearMap.smul_apply]

theorem d_product (x : G.obj ⦋n⦌) :
    (d G n (ofMul x)).toMul =
      product (group G) (evens n) x * (product (group G) (odds n) x)⁻¹ := by
  rw [d_apply, toMul_ofMul, alternating_eq]
  rfl

theorem d_zero_iff (x : G.obj ⦋n⦌) : d G n (ofMul x) = 0 ↔ Cycle (group G) x := by
  rw [← toMul.injective.eq_iff, d_product]
  exact mul_inv_eq_one

/-- Ordinary additive cohomology of the cosimplicial abelian group. -/
abbrev H := (complex G).homology n

abbrev Z := LinearMap.ker (d G n)

def cls : Z G n →ₗ[ℤ] H G n :=
  CochainOf.classOf (AlternatingCofaceMapComplex.objD (modules G))
    (AlternatingCofaceMapComplex.d_squared (modules G)) n

theorem cls_surjective : Function.Surjective (cls G n) :=
  CochainOf.classOf_surjective _ _ _

theorem cls_zero (x : Z G 0) : cls G 0 x = 0 ↔ x.val = 0 :=
  CochainOf.zero_classOf_eq_zero _ (AlternatingCofaceMapComplex.d_squared (modules G)) _

theorem cls_succ (x : Z G (n+1)) :
    cls G (n+1) x = 0 ↔ ∃ b, d G n b = x.val :=
  CochainOf.succ_classOf_eq_zero _ (AlternatingCofaceMapComplex.d_squared (modules G)) _ _

end Abelian

end CatLib.Cosimplicial
