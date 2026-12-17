/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:45:10 +08:00
-/
module

public import CatLib.TwoCategory.Local.Ordered.Basic
public import CatLib.TwoCategory.Local.Gray.LocalMap

/-! # The local hom categories

The local compatibility relation in Décoppet–Xu, equation (24), holds
for each coherent right module map between ordered local objects. The
locally discrete presentation represents the actual category of these
maps and their compatible 2-cells.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered.Alg
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {P : Type u} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {S T U V : Alg P}
namespace Local
variable {b : Braiding (gray P)} (m n : S.Local b)

/-- Both pastings in the locality equation are the same 2-cell. -/
theorem compatible (f : m.module.act.Map n.module.act) : m.hol.Compatible n.hol f :=
  Subsingleton.elim _ _

/-- The inclusion of local module maps is an equivalence. -/
instance forget_isEquivalence : (m.hol.forget n.hol).IsEquivalence where
  essSurj := ⟨fun f => ⟨⟨f,compatible m n f⟩, ⟨Iso.refl _⟩⟩⟩

/-- Realization of the presented hom category by actual local maps and 2-cells. -/
def localHomEquivalence :
    (LocallyDiscrete.mk m ⟶ LocallyDiscrete.mk n) ≌ m.hol.Map n.hol :=
  (homEquivalence m n).trans (m.hol.forget n.hol).asEquivalence.symm

end Local
end CatLib.TwoCategory.Gray.Ordered.Alg
