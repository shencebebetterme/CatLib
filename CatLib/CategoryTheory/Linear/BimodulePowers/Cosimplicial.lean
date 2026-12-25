/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:34:24 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.OrderMaps
public import CatLib.CategoryTheory.Monoidal.TensorNerve.CoordinateChange
public import CatLib.Algebra.Cosimplicial.Tangent.Tensor


/-! # The cosimplicial comparison for bimodules

Multiplication of adjacent factors is generally not an algebra map on
the ambient tensors. On centres it is, by the evaluation formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimodulePowers
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct CatLib.BimoduleCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
variable {n : ℕ}
open CatLib.TensorNerve
variable {S : Type u} [Ring S] [Algebra k S] {m : ℕ}
local notation "𝓑" => Modules k R

open CatLib.Cosimplicial SimplexCategory Simplicial
variable {l : ℕ}
variable (k R)
local notation "F" => 𝟭 (Modules k R)

/-- The canonical action of an order map on the centres. -/
def centreMap (f : Fin (n+1) →o Fin (m+1)) : centre k R n →ₐ[k] centre k R m :=
  (diagramEquiv k R m).symm.toAlgHom.comp ((actAlg k f).comp (diagramEquiv k R n).toAlgHom)

variable {k R}

theorem centreMap_val (f : Fin (n+1) →o Fin (m+1)) (z : centre k R n) :
    (centreMap k R f z).val = push k R f z.val := by
  have h := value_act f (diagramEquiv k R n z)
  rw [AlgEquiv.symm_apply_apply] at h
  exact h

theorem push_central (f : Fin (n+1) →o Fin (m+1)) {z : power k R n}
    (h : z ∈ centre k R n) : push k R f z ∈ centre k R m := by
  rw [← centreMap_val f (⟨z,h⟩ : centre k R n)]
  exact Subtype.property _

theorem diagramEquiv_map (f : Fin (n+1) →o Fin (m+1)) (z : centre k R n) :
    diagramEquiv k R m (centreMap k R f z) = TensorNerve.act f (diagramEquiv k R n z) :=
  (diagramEquiv k R m).apply_symm_apply _

theorem centreMap_id (z : centre k R n) : centreMap k R OrderHom.id z = z := by
  apply (diagramEquiv k R n).injective
  rw [diagramEquiv_map, act_id]

theorem centreMap_comp (f : Fin (n+1) →o Fin (m+1)) (g : Fin (m+1) →o Fin (l+1))
    (z : centre k R n) :
    centreMap k R (g.comp f) z = centreMap k R g (centreMap k R f z) := by
  apply (diagramEquiv k R l).injective
  rw [diagramEquiv_map, act_comp, diagramEquiv_map, diagramEquiv_map]

variable (k R)

/-- The cosimplicial algebra of centres. -/
def algebra : CosimplicialObject (AlgCat.{u} k) where
  obj I := AlgCat.of k (centre k R I.len)
  map f := AlgCat.ofHom (centreMap k R f.toOrderHom)
  map_id _ := AlgCat.hom_ext _ (AlgHom.ext centreMap_id)
  map_comp f g := AlgCat.hom_ext _ (AlgHom.ext (centreMap_comp f.toOrderHom g.toOrderHom))

theorem commutative (n : ℕ) : CommutativeTo n (algebra k R) := by
  intro I J f g _ x y
  exact mul_comm (show centre k R J.len from (algebra k R).map f x)
    (show centre k R J.len from (algebra k R).map g y)

/-- The diagram version, including all cofaces and codegeneracies. -/
def comparison : Tangent.AlgebraIso (algebra k R) (endomorphisms (F) k) where
  app I := diagramEquiv k R I.len
  natural f z := (diagramEquiv_map f.toOrderHom z).symm

/-- Davydov's Proposition 6 for the tensor powers of the identity functor
of the category of k-central R-bimodules. -/
def powerComparison : Tangent.AlgebraIso (algebra k R) (powerAlgebra (F) k) :=
  (comparison k R).trans (algebraCoordinates (F) k)

theorem powerComparison_app (I : SimplexCategory) (z : centre k R I.len) :
    (powerComparison k R).app I z = powerEquiv k R I.len z := rfl

end CatLib.BimodulePowers
