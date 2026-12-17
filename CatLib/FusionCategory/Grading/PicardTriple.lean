/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:33:52 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardMultiplication
public import CatLib.TensorCategory.Module.BalancedTriple

/-!
# Triple products of homogeneous bimodule categories

For a system `M_g ⊠ M_h ≃ M_(gh)` the two iterated products have a
common target `M_(g(hl))`. Only the left one requires transport of its
output along `(gh)l = g(hl)`. No reassociation is selected here.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] (P : PicardMultiplication k G B)

/-- The homogeneous bifunctor `M_g × M_h ⥤ M_t` with `g*h = t`. -/
abbrev multiplyTo {g h t : G} (e : g*h = t) :
    (P.piece g).carrier × (P.piece h).carrier ⥤ (P.piece t).carrier :=
  (P.productTo e).tensor.obj.toFunctor

/-- The iterated tensor product `(m ⊠ n) ⊠ p`, reindexed by `(gh)l = g(hl)`. -/
def tripleLeft (g h l : G) :
    (P.piece g).carrier × (P.piece h).carrier × (P.piece l).carrier ⥤
      (P.piece (g*(h*l))).carrier :=
  let xy := (CategoryTheory.Prod.fst (P.piece g).carrier
    ((P.piece h).carrier × (P.piece l).carrier)).prod'
      (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _) ⋙ (P.product g h).tensor.obj.toFunctor
  xy.prod' (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _) ⋙
    P.multiplyTo (mul_assoc g h l)

/-- The iterated tensor product `m ⊠ (n ⊠ p)`. -/
def tripleRight (g h l : G) :
    (P.piece g).carrier × (P.piece h).carrier × (P.piece l).carrier ⥤
      (P.piece (g*(h*l))).carrier :=
  (𝟭 (P.piece g).carrier).prod (P.product h l).tensor.obj.toFunctor ⋙
    (P.product g (h*l)).tensor.obj.toFunctor

/-- A choice of reassociations with the two degrees of multiplication
recorded in the functors. -/
abbrev Reassociation := ∀ g h l, P.tripleLeft g h l ≅ P.tripleRight g h l

/-- The reassociations respect both outer actions and the two internal
balancings, without imposing a pentagon on quadruples. -/
def CompatibleReassociation (a : P.Reassociation) : Prop :=
  ∀ g h l, BalancedBifunctor.IsReassociation (P.product g h).outer
    (P.productTo (mul_assoc g h l)).outer (P.product h l).outer
    (P.product g (h*l)).outer (a g h l)

end CatLib.PicardMultiplication
