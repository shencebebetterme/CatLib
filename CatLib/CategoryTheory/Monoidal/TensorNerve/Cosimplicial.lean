/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:02:19 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Endomorphisms
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The cosimplicial algebra and group of a monoidal functor

Davydov, [*Twisting of monoidal structures*](https://arxiv.org/abs/q-alg/9703001), §4.
All simplicial identities follow from composition for arbitrary order maps.
The group version does not need an additive target.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w

open SimplexCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type*} [Category.{w} D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- Tensor diagrams of length `n`. -/
abbrev Strings (C : Type*) [Category* C] [MonoidalCategory C] (n : ℕ) :=
  Diagram C (Fin (n + 1))

/-- The group of automorphisms of the whole tensor product. -/
abbrev Automorphisms (n : ℕ) := Aut (total F (Fin (n + 1)))

variable {F} in
/-- The induced map on automorphisms. -/
def actAut {I J : SimplexCategory} (f : I ⟶ J) :
    Automorphisms F I.len →* Automorphisms F J.len :=
  (Aut.unitsEndEquivAut _).toMonoidHom.comp
    ((Units.map (act f.toOrderHom)).comp (Aut.unitsEndEquivAut _).symm.toMonoidHom)

theorem aut_toEnd_injective {E : Type*} [Category* E] {X : E} : Function.Injective (Aut.toEnd (X := X)) :=
  fun _ _ e => Aut.ext (Iso.ext (congrArg End.asHom e))

theorem actAut_toEnd {I J : SimplexCategory} (f : I ⟶ J) (a : Automorphisms F I.len) :
    (actAut f a).toEnd = act f.toOrderHom a.toEnd := rfl

/-- Davydov's `A⁎(F)`. -/
def automorphisms : CosimplicialObject GrpCat.{max u v w} where
  obj n := GrpCat.of (Automorphisms F n.len)
  map f := GrpCat.ofHom (actAut f)
  map_id I := GrpCat.hom_ext (MonoidHom.ext fun a => by
    apply Aut.ext
    apply Iso.ext
    exact congrArg End.asHom (act_id (a : Automorphisms F I.len).toEnd))
  map_comp {I J K} f g := GrpCat.hom_ext (MonoidHom.ext fun a => by
    apply Aut.ext
    apply Iso.ext
    exact congrArg End.asHom (act_comp f.toOrderHom g.toOrderHom (a : Automorphisms F I.len).toEnd))

variable (R : Type*) [CommRing R] [Preadditive D] [MonoidalPreadditive D]
  [Linear R D] [MonoidalLinear R D]

/-- Davydov's `E⁎(F)`. -/
def endomorphisms : CosimplicialObject (AlgCat.{max u v w} R) where
  obj n := AlgCat.of R (Cochains F (Fin (n.len + 1)))
  map f := AlgCat.ofHom (actAlg R f.toOrderHom)
  map_id _ := AlgCat.hom_ext _ (AlgHom.ext fun t => act_id t)
  map_comp f g := AlgCat.hom_ext _ (AlgHom.ext fun t => act_comp f.toOrderHom g.toOrderHom t)

/-- The coface indexed by a skipped vertex. -/
theorem coface_apply {n : ℕ} (i : Fin (n + 2)) (t : Cochains F (Fin (n + 1))) :
    (endomorphisms F R).δ i t = act (δ i).toOrderHom t := rfl

/-- The codegeneracy indexed by a repeated vertex. -/
theorem codegeneracy_apply {n : ℕ} (i : Fin (n + 1)) (t : Cochains F (Fin (n + 2))) :
    (endomorphisms F R).σ i t = act (σ i).toOrderHom t := rfl

end CatLib.TensorNerve
