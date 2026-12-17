/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:02:16 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.MarkedCompositor
public import CatLib.TwoCategory.Modules.Relative.MarkedNaturality

/-! # Associator pastings on marked triples

These comparisons follow the identity and composition constraints of
the two iterated tensor pseudofunctors, in the order of their factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory.MarkedFamily
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {I : Type*}
    {A B C D : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C] [FusionCategory k D]
    {M M' M'' : MarkedFamily k I A B} {N N' N'' : MarkedFamily k I B C}
    {P P' P'' : MarkedFamily k I C D}

namespace Cell
local notation "a" => Arrow.assoc M N P
local notation "a'" => Arrow.assoc M' N' P'
local notation "a''" => Arrow.assoc M'' N'' P''

section
variable (M N P)

/-- The unit constraint of the left-associated ternary product. -/
def tripleIdLeft :
    Cell (((Arrow.id M).tensor (Arrow.id N)).tensor (Arrow.id P)) (Arrow.id ((M.tensor N).tensor P)) :=
  ((((refl (Arrow.id M)).tensor (refl (Arrow.id N))).trans (tensorId M N)).tensor
    (refl (Arrow.id P))).trans (tensorId (M.tensor N) P)

/-- The unit constraint of the right-associated ternary product. -/
def tripleIdRight :
    Cell ((Arrow.id M).tensor ((Arrow.id N).tensor (Arrow.id P))) (Arrow.id (M.tensor (N.tensor P))) :=
  let x := refl (Arrow.id M)
  let y := refl (Arrow.id N)
  ((x.trans x).tensor (((y.trans y).tensor (refl (Arrow.id P))).trans (tensorId N P))).trans
    (tensorId M (N.tensor P))

end

variable (F : Arrow M M') (G : Arrow N N') (H : Arrow P P')
    (F' : Arrow M' M'') (G' : Arrow N' N'') (H' : Arrow P' P'')
local notation "l" => (F.tensor G).tensor H
local notation "r" => F.tensor (G.tensor H)
local notation "l'" => (F'.tensor G').tensor H'
local notation "r'" => F'.tensor (G'.tensor H')

/-- The compositor of the left-associated ternary product. -/
def tripleCompLeft :
    Cell (((F.comp F').tensor (G.comp G')).tensor (H.comp H')) ((l).comp (l')) :=
  let x := refl (F.comp F')
  let y := refl (G.comp G')
  ((((x.tensor y).trans (tensorComp F G F' G').symm).tensor (refl (H.comp H')))).trans
    (tensorComp (F.tensor G) H (F'.tensor G') H').symm

/-- The compositor of the right-associated ternary product. -/
def tripleCompRight :
    Cell ((F.comp F').tensor ((G.comp G').tensor (H.comp H'))) ((r).comp (r')) :=
  let x := refl (F.comp F')
  let y := refl (G.comp G')
  ((x.trans x).tensor (((y.trans y).tensor (refl (H.comp H'))).trans
    (tensorComp G H G' H').symm)).trans (tensorComp F (G.tensor H) F' (G'.tensor H')).symm

/-- Naturality of reassociation past the two successive triples. -/
def pastTwo :
    Cell ((((F.comp F').tensor (G.comp G')).tensor (H.comp H')).comp (a''))
      ((a).comp ((r).comp (r'))) :=
  ((tripleCompLeft F G H F' G' H').post (a'')).trans
    ((assoc (l) (l') (a'')).trans
      (((assocNatural F' G' H').pre (l)).trans
        ((assoc (l) (a') (r')).symm.trans
          (((assocNatural F G H).post (r')).trans (assoc (a) (r) (r'))))))

end Cell
end CatLib.FiniteSemisimpleBimoduleCategory.MarkedFamily
