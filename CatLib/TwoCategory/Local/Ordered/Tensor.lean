/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:39:18 +08:00
-/
module

public import CatLib.TwoCategory.Local.Ordered.Actions

/-! # The universal relative tensor of ordered modules

For a right module `m` and a left module `n` over `S` the two maps
from `(m ⊗ S) ⊗ n` to `m ⊗ n` are parallel, hence equal. We prove the
coequalizer property, its preservation under every functor, and the
2-universal property as an equivalence with balanced arrows, natural
under postcomposition. Compare Décoppet–Xu, *Local Modules in Braided
Monoidal 2-Categories*, §1.4 (https://arxiv.org/abs/2307.02843).
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered.Alg
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {P : Type u} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {S T U V : Alg P}
open CategoryTheory.Limits
attribute [local instance] orderedThin

namespace Interface

/-- A map of interfaces preserves both module structures. Mixed coherence
and the two separate module coherences hold by uniqueness of 2-cells. -/
structure Map (x y : Interface S T) where
  /-- Underlying 1-cell. -/
  hom : LocallyDiscrete.mk x.obj ⟶ LocallyDiscrete.mk y.obj
  /-- Compatibility with the left action. -/
  left : x.left.act ≫ hom ≅ (gray P).L ⟨T.obj⟩ hom ≫ y.left.act
  /-- Compatibility with the right action. -/
  right : x.right.act ≫ hom ≅ (gray P).R hom ⟨S.obj⟩ ≫ y.right.act

/-- The order on the carriers represents all maps of interfaces. -/
def maps (x y : Interface S T) : (x ⟶ y) ≃ Map x y where
  toFun f := ⟨⟨homOfLE (leOfHom f)⟩, eqToIso (Subsingleton.elim _ _),
    eqToIso (Subsingleton.elim _ _)⟩
  invFun f := homOfLE (leOfHom f.hom.as)
  left_inv _ := Subsingleton.elim _ _
  right_inv f := by
    obtain ⟨u,l,r⟩ := f
    congr 1

/-- Composition of interfaces has the relative tensor universal property. -/
def compIsColimit (x : Interface S T) (y : Interface T U) :
    IsColimit (balancing (interfaces S T x) (interfaces T U y)) :=
  relativeIsColimit _ _

end Interface

namespace Relative
variable (m : S.RightObject) (n : Ordered.Module S.alg)

/-- The representing object of the balanced tensor product. -/
abbrev obj : LocallyDiscrete P := ⟨m.obj * n.obj⟩

/-- Contract the middle algebra by its right action on `m`. -/
abbrev first : LocallyDiscrete.mk ((m.obj * S.obj) * n.obj) ⟶ obj m n :=
  (gray P).R m.act.act ⟨n.obj⟩

/-- Reassociate and contract by the left action on `n`. -/
abbrev second : LocallyDiscrete.mk ((m.obj * S.obj) * n.obj) ⟶ obj m n :=
  (gray P).α ⟨m.obj⟩ ⟨S.obj⟩ ⟨n.obj⟩ ≫ (gray P).L ⟨m.obj⟩ n.act.act

/-- A map equipped with an invertible balancing 2-cell between the two
ways of acting at the middle vertex. -/
structure Balanced (z : LocallyDiscrete P) where
  /-- Underlying 1-cell. -/
  hom : obj m n ⟶ z
  /-- The balancing isomorphism. -/
  cell : first m n ≫ hom ≅ second m n ≫ hom

omit [Monoid P] [MulLeftMono P] [MulRightMono P] in
/-- All parallel 2-cell composites in the balanced associativity,
unit and morphism diagrams agree. -/
theorem coherence {x y : LocallyDiscrete P} {f g : x ⟶ y} (s t : f ≅ g) : s = t :=
  Iso.ext (Subsingleton.elim _ _)

instance (z : LocallyDiscrete P) : Subsingleton (Balanced m n z) where
  allEq f g := by
    obtain ⟨i,s⟩ := f
    obtain ⟨j,t⟩ := g
    obtain rfl : i = j := Subsingleton.elim _ _
    obtain rfl : s = t := coherence _ _
    rfl

/-- The universal balanced arrow is the identity on the underlying tensor. -/
def projection : Balanced m n (obj m n) :=
  ⟨𝟙 _, eqToIso (Subsingleton.elim _ _)⟩

variable {m n} {z w : LocallyDiscrete P}

/-- Postcompose a balancing by a 1-cell. -/
def Balanced.post (f : Balanced m n z) (u : z ⟶ w) : Balanced m n w :=
  ⟨f.hom ≫ u, (α_ _ _ _).symm ≪≫ whiskerRightIso f.cell u ≪≫ α_ _ _ _⟩

variable (m n)

/-- The 2-universal property. Both categories are discrete since all
2-cells are identities. The forward functor sends `u` to the projection
postcomposed by `u`. -/
def universal (z : LocallyDiscrete P) :
    (obj m n ⟶ z) ≌ Discrete (Balanced m n z) :=
  Discrete.equivalence {
    toFun := fun u => (projection m n).post ⟨u⟩
    invFun := fun f => f.hom.as
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _ }

theorem universal_post (f : obj m n ⟶ z) (u : z ⟶ w) :
    ((universal m n w).functor.obj (f ≫ u)).as =
      ((universal m n z).functor.obj f).as.post u :=
  Subsingleton.elim _ _

/-- Every 2-cell between the underlying arrows is compatible with the
two balancings. -/
theorem balanced_naturality (f g : Balanced m n z) (η : f.hom ⟶ g.hom) :
    first m n ◁ η ≫ g.cell.hom = f.cell.hom ≫ second m n ◁ η :=
  Subsingleton.elim _ _

/-- Ordinary coequalizer on the underlying category of the ordered monoid. -/
def cofork : Cofork (first m n).as (second m n).as :=
  Cofork.ofπ (projection m n).hom.as (Subsingleton.elim _ _)

def isColimit : IsColimit (cofork m n) :=
  Cofork.IsColimit.mk _ (fun s => s.π) (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _)

variable {D : Type*} [Category* D] (F : P ⥤ D)

/-- Image of the balanced projection by an arbitrary functor. -/
def mapped : Cofork (F.map (first m n).as) (F.map (second m n).as) :=
  Cofork.ofπ (F.map (projection m n).hom.as) (by
    rw [Subsingleton.elim (first m n) (second m n)])

/-- Tensoring on either side preserves this quotient. In fact the
coequalizer is absolute since its projection is an identity. -/
def mappedIsColimit : IsColimit (mapped m n F) := by
  refine Cofork.IsColimit.mk _ (fun s => s.π) (fun s => ?_) (fun s u h => ?_)
  · change F.map (𝟙 (m.obj * n.obj)) ≫ s.π = s.π
    rw [F.map_id, Category.id_comp]
  · change F.map (𝟙 (m.obj * n.obj)) ≫ u = s.π at h
    rwa [F.map_id, Category.id_comp] at h

end Relative
end CatLib.TwoCategory.Gray.Ordered.Alg
