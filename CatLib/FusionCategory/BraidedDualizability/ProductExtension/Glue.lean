/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Monoidal functors of four variables, glued from extensions of their two slots.
-/
public import CatLib.TensorCategory.Presentable.CentralFunctor
public import CatLib.TensorCategory.ProdBraided.Laws
public import CatLib.TensorCategory.Presentable.Central

@[expose] public section
/-! # Gluing the slots of a functor of pairs of pairs -/

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ u₁ u₂ u₃ u₄ u₅ u₆ u₇

namespace BraidedDualizability.ProductExtension

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The componentwise braiding of a product of two braided categories. -/
@[instance_reducible]
def pairBraiding {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D] :
    BraidedCategory (C × D) where
  braiding p q := (β_ p.1 q.1).prod (β_ p.2 q.2)
  braiding_naturality_right p _ _ f :=
    Prod.ext (BraidedCategory.braiding_naturality_right p.1 f.1)
      (BraidedCategory.braiding_naturality_right p.2 f.2)
  braiding_naturality_left f r :=
    Prod.ext (BraidedCategory.braiding_naturality_left f.1 r.1)
      (BraidedCategory.braiding_naturality_left f.2 r.2)
  hexagon_forward p q r :=
    Prod.ext (BraidedCategory.hexagon_forward p.1 q.1 r.1)
      (BraidedCategory.hexagon_forward p.2 q.2 r.2)
  hexagon_reverse p q r :=
    Prod.ext (BraidedCategory.hexagon_reverse p.1 q.1 r.1)
      (BraidedCategory.hexagon_reverse p.2 q.2 r.2)

end BraidedDualizability.ProductExtension
