/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:07:28 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Bicategory
public import CatLib.TwoCategory.Local.Gray.Mate
public import CatLib.TwoCategory.Adjoints

/-! # Adjoints of local module maps

The two sides of the locality equation compare the ordinary action
with the action after a double crossing. Their comparison squares on
adjoint maps are mates. Thus either adjoint satisfies the equation
if and only if the other does, and the underlying unit and counit
define a local adjunction. This proves the adjoint-lifting step of
Décoppet–Xu, Proposition 2.3.1 (https://arxiv.org/abs/2307.02843),
without requiring any finiteness or separability assumptions.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Algebra
open RightModule
variable {A : B} {S : Algebra G A} {b : Braiding G} {k : S.Braided b}

namespace RightModule.Holonomy
variable {X Y Z : B} {M : S.RightModule X} {N : S.RightModule Y} {P : S.RightModule Z}

/-- The action with a full turn before it. -/
abbrev turned (b : Braiding G) (M : S.RightModule X) :=
  b.braid.atPair X A ≫ b.braid.atPair A X ≫ M.act

/-- Naturality of the turned action in all right module transformations. -/
theorem around_natural (b : Braiding G) {F H : M.Map N} (u : F ⟶ H) :
    (G.tensoringRight A).map₂ u.cell ▷ turned b N ≫ (around b H).hom =
      (around b F).hom ≫ turned b M ◁ u.cell :=
  (paste (slide₁ M N b) (paste (slide₂ M N b) (actIso M N).symm)).hom.naturality u

/-- The turned square on the identity is the pseudonaturality unit
square, with the compositor of the functor tensoring on the right. -/
theorem turned_id (b : Braiding G) (M : S.RightModule X) :
    around b M.id = Square.unit (G.tensoringRight A).toPseudofunctor (turned b M) := by
  have i : IsIdentity ((G.tensoringRight A).mapId X) :=
    ⟨_, (G.tensoringRight A).mapId_eq_eqToIso X⟩
  apply IsIdentity.unique (around_id b M)
  unfold Square.unit
  rw [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
  exact (i.right _).trans ((IsIdentity.transport _).trans (IsIdentity.transport _).symm)

/-- The turned square on a composite is the composite of the squares. -/
theorem turned_comp (b : Braiding G) (F : M.Map N) (H : N.Map P) :
    around b (F.comp H) =
      Square.chain (G.tensoringRight A).toPseudofunctor (around b F) (around b H) := by
  change compAround F H b = _
  rw [compAround_eq]
  apply Iso.ext
  simp only [Square.change, Square.chain, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, Iso.refl_inv, whiskerLeft_id, Category.comp_id]

end RightModule.Holonomy

namespace Module
open RightModule.Holonomy
variable {M N : S.Module} {F : M ⟶ N} {H : N ⟶ M}
    (a : Bicategory.Adjunction F H)

/-- The unit of the underlying adjunction is the underlying module unit. -/
theorem forget_unit : ((forget S).mapAdjunction a).unit = a.unit.cell := by
  rw [StrictPseudofunctor.mapAdjunction_unit']
  change 𝟙 _ ≫ a.unit.cell ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- Action comparisons on adjoints are mates. -/
theorem act_mate :
    mateEquiv ((G.tensoringRight A).mapAdjunction ((forget S).mapAdjunction a))
      ((forget S).mapAdjunction a) F.act.hom = H.act.inv := by
  apply Square.mate_of_unit (G.tensoringRight A).toPseudofunctor
    ((forget S).mapAdjunction a) F.act.symm H.act.symm
  rw [forget_unit, ← comp_square, ← id_square]
  exact Cell.rev a.unit

/-- Double-crossing comparisons on adjoints are mates as well. -/
theorem around_mate (b : Braiding G) :
    mateEquiv ((G.tensoringRight A).mapAdjunction ((forget S).mapAdjunction a))
      ((forget S).mapAdjunction a) (around b F).inv = (around b H).hom := by
  apply Square.mate_of_unit (G.tensoringRight A).toPseudofunctor
    ((forget S).mapAdjunction a) (around b F) (around b H)
  erw [forget_unit, ← turned_comp, ← turned_id b M.action]
  exact around_natural b a.unit

include a in
/-- The adjunction identifies the two holonomy compatibility conditions. -/
theorem compatible_adjunction (h : M.action.Holonomy k) (t : N.action.Holonomy k) :
    h.Compatible t F ↔ t.Compatible h H := by
  rw [compatible_iff, compatible_iff]
  exact Square.mate_iff (G.tensoringRight A).toPseudofunctor ((forget S).mapAdjunction a)
    (around b F) (around b H) F.act.symm H.act.symm h.hol t.hol (around_mate a b) (act_mate a)

end Module

namespace LocalModule
variable {M N : LocalModule k}

/-- The right module adjunction lifts with the same unit and counit. -/
def liftAdjunction {F : M ⟶ N} {H : N ⟶ M}
    (a : Bicategory.Adjunction F.obj H.obj) : Bicategory.Adjunction F H where
  unit := ObjectProperty.homMk a.unit
  counit := ObjectProperty.homMk a.counit
  left_triangle := ObjectProperty.hom_ext _ a.left_triangle
  right_triangle := ObjectProperty.hom_ext _ a.right_triangle

/-- A chosen right adjoint of the underlying module map lifts. -/
def liftRight (F : M ⟶ N) {H : N.base ⟶ M.base}
    (a : Bicategory.Adjunction F.obj H) : Σ K : N ⟶ M, Bicategory.Adjunction F K :=
  ⟨⟨H, (Module.compatible_adjunction a M.holonomy N.holonomy).mp F.property⟩, liftAdjunction a⟩

/-- A chosen left adjoint of the underlying module map lifts. -/
def liftLeft (F : M ⟶ N) {H : N.base ⟶ M.base}
    (a : Bicategory.Adjunction H F.obj) : Σ K : N ⟶ M, Bicategory.Adjunction K F :=
  ⟨⟨H, (Module.compatible_adjunction a N.holonomy M.holonomy).mpr F.property⟩, liftAdjunction a⟩

/-- Existence of adjoints descends from right modules to local modules. -/
instance [HasAdjoints S.Module] : HasAdjoints (LocalModule k) where
  isLeftAdjoint F := by
    let := HasAdjoints.isLeftAdjoint F.obj
    exact Bicategory.IsLeftAdjoint.mk (liftRight F (Bicategory.Adjunction.ofIsLeftAdjoint F.obj)).2
  isRightAdjoint F := by
    let := HasAdjoints.isRightAdjoint F.obj
    exact Bicategory.IsRightAdjoint.mk (liftLeft F (Bicategory.Adjunction.ofIsRightAdjoint F.obj)).2

end LocalModule
end Algebra
end CatLib.TwoCategory.Gray
