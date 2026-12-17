/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:35:20 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligne

/-! # The category of pairs of a balanced bifunctor

For `B : M × N ⥤ P`, keep the objects `(m,n)` but use all the morphisms
`B(m,n) ⟶ B(m',n')` in `P`. The balancing of `B` already lives in this
category of pairs. A linear functor out of it can be specified by its action
on these morphisms, agreeing with another balanced bifunctor on the pure
arrows and the balancing comparisons.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {C M N P D : Type*} [Category* C] [Category* M] [Category* N] [Category* P] [Category* D]
  [MonoidalCategory C] [MonoidalRightAction C M] [MonoidalLeftAction C N]
  (B : BalancedBifunctor C M N P)

/-- Objects of the image with their presentation as pairs retained. -/
abbrev Pairs := InducedCategory P B.toFunctor.obj

/-- Forget the chosen pair and retain its image in `P`. -/
abbrev inclusion : B.Pairs ⥤ P := inducedFunctor B.toFunctor.obj

/-- The balanced exterior bifunctor into the full category of pairs. -/
def pairs : BalancedBifunctor C M N B.Pairs where
  toFunctor := {
    obj := fun x => x
    map := fun f => InducedCategory.homMk (B.toFunctor.map f)
    map_id := fun x => InducedCategory.hom_ext (B.toFunctor.map_id x)
    map_comp := fun f g => InducedCategory.hom_ext (B.toFunctor.map_comp f g) }
  balance m x n := InducedCategory.isoMk (B.balance m x n)
  naturality f g h := InducedCategory.hom_ext (B.naturality f g h)
  associativity m x y n := InducedCategory.hom_ext (B.associativity m x y n)
  unit m n := InducedCategory.hom_ext (B.unit m n)

variable (k : Type*) [Field k] [Preadditive P] [Preadditive D] [Linear k P] [Linear k D]

/-- Linear action on all morphisms between pairs. The two equations
`map_pure` and `map_balance` include the action on the identity morphisms. -/
structure PairMaps (B : BalancedBifunctor C M N P) (H : BalancedBifunctor C M N D) where
  map : ∀ x y : M × N, (B.toFunctor.obj x ⟶ B.toFunctor.obj y) →ₗ[k]
    (H.toFunctor.obj x ⟶ H.toFunctor.obj y)
  map_comp : ∀ {x y z : M × N} (f : B.toFunctor.obj x ⟶ B.toFunctor.obj y)
    (g : B.toFunctor.obj y ⟶ B.toFunctor.obj z),
      map x z (f ≫ g) = map x y f ≫ map y z g
  map_pure : ∀ {x y : M × N} (f : x ⟶ y), map x y (B.toFunctor.map f) = H.toFunctor.map f
  map_balance : ∀ m t n, map (m ⊙ᵣ t,n) (m,t ⊙ₗ n) (B.balance m t n).hom =
    (H.balance m t n).hom

namespace PairMaps
variable {B k} {H : BalancedBifunctor C M N D} (w : PairMaps k B H)

/-- The functor determined by the specified linear maps on pairs. -/
def toFunctor : B.Pairs ⥤ D where
  obj x := H.toFunctor.obj x
  map {x y} f := w.map x y f.hom
  map_id x := by
    change w.map x x (𝟙 (B.toFunctor.obj x)) = 𝟙 (H.toFunctor.obj x)
    rw [← B.toFunctor.map_id, w.map_pure, H.toFunctor.map_id]
  map_comp f g := w.map_comp f.hom g.hom

instance : w.toFunctor.Additive where
  map_add {x y f g} := (w.map x y).map_add f.hom g.hom

instance : w.toFunctor.Linear k where
  map_smul {x y} f c := (w.map x y).map_smul c f.hom

/-- The functor on pairs realizes the balanced bifunctor with identity components. -/
def iso : B.pairs.postcompose w.toFunctor ≅ H :=
  BalancedBifunctor.isoMk (NatIso.ofComponents (fun x => Iso.refl (H.toFunctor.obj x)) (by
    intro x y f
    change w.map x y (B.toFunctor.map f) ≫ 𝟙 _ = 𝟙 _ ≫ H.toFunctor.map f
    rw [w.map_pure, Category.id_comp, Category.comp_id])) (by
    intro m t n
    change w.map _ _ (B.balance m t n).hom ≫ 𝟙 _ = 𝟙 _ ≫ (H.balance m t n).hom
    rw [w.map_balance, Category.id_comp, Category.comp_id])

end PairMaps
end CatLib.BalancedBifunctor
