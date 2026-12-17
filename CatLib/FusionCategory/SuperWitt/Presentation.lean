/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:01:46 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Center
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The super-Witt presentation

Generators are slightly degenerate braided fusion categories with chosen
`sVec` centers. The relations identify braided-equivalent categories, add
complementary factors over the common center and kill relative centers.
The product witnesses carry actual embeddings and the relative centers
are full subcategories of Drinfeld centers.

See Davydov–Nikshych–Ostrik, *On the structure of the Witt group of
braided fusion categories*, §5.1, in particular Definition 5.7.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FreeAbelianGroup
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]

namespace SuperWitt

/-- The relations from braided equivalence, relative products and relative centers. -/
inductive Relation : FreeAbelianGroup (Model k) → Prop
  | equiv (X Y : Model k) (e : LinearBraidedEquivalence k X.C Y.C) : Relation (of X - of Y)
  | product (X Y Z : Model k) (p : Product X Y Z) : Relation (of X + of Y - of Z)
  | center (A : Type (u+1)) [Category.{u} A] [FusionCategory k A] (T : Over k A) :
      Relation (of T.center)

/-- The subgroup of relations among the categorical generators. -/
def relations := AddSubgroup.closure {x | Relation k x}

end SuperWitt

/-- The additive super-Witt group `sW = W(sVec)` by generators and relations. -/
abbrev SuperWittGroup := FreeAbelianGroup (SuperWitt.Model k) ⧸ SuperWitt.relations k

namespace SuperWitt
variable {k}

/-- The class of a slightly degenerate braided fusion category. -/
def classOf (X : Model k) : SuperWittGroup k :=
  QuotientAddGroup.mk' (relations k) (of X)

private theorem kill {x : FreeAbelianGroup (Model k)} (hx : Relation k x) :
    QuotientAddGroup.mk' (relations k) x = 0 :=
  (QuotientAddGroup.eq_zero_iff x).mpr (AddSubgroup.subset_closure hx)

/-- Braided-equivalent categories represent the same super-Witt class. -/
theorem of_equivalence {X Y : Model k} (e : LinearBraidedEquivalence k X.C Y.C) :
    classOf X = classOf Y := by
  simpa only [map_sub, sub_eq_zero, classOf] using kill (.equiv X Y e)

/-- A relative decomposition gives `[X] + [Y] = [X ⊠_{sVec} Y]`. -/
theorem Product.add {X Y Z : Model k} (p : Product X Y Z) : classOf X + classOf Y = classOf Z := by
  simpa only [map_sub, map_add, sub_eq_zero, classOf] using kill (.product X Y Z p)

/-- Relative Drinfeld centers are trivial in the super-Witt group. -/
@[simp] theorem center_zero {A : Type (u+1)} [Category.{u} A] [FusionCategory k A] (T : Over k A) :
    classOf T.center = 0 := kill (.center A T)

/-- The decomposition `X ⊠_{sVec} sVec ≃ X` via the identity and the center embedding. -/
def Model.unitProduct (X : Model k) : Product X (sVec k) X where
  left := LinearBraidedEmbedding.id k X.C
  right := X.base.toLinearBraidedEmbedding
  centralizer W := (X.base.transparent W).trans
    ⟨fun h V => (h V).symm, fun h V => (h V).symm⟩
  base_transparent V := (X.base.transparent _).mp (X.base.F.obj_mem_essImage V)

/-- Super vector spaces represent the additive identity. -/
@[simp] theorem sVec_zero : classOf (sVec k) = 0 :=
  add_left_cancel ((Model.unitProduct (sVec k)).add.trans (add_zero _).symm)

variable {B : Type*} [AddCommGroup B]

/-- Conditions for a rule `f(C)` to extend to super-Witt classes. -/
structure IsInvariant (f : Model k → B) : Prop where
  equiv (X Y) (e : LinearBraidedEquivalence k X.C Y.C) : f X = f Y
  add (X Y Z) (p : Product X Y Z) : f X + f Y = f Z
  zero (A : Type (u+1)) [Category.{u} A] [FusionCategory k A] (T : Over k A) : f T.center = 0

/-- Extend an invariant to an additive homomorphism on the super-Witt group. -/
def descend (f : Model k → B) (h : IsInvariant f) : SuperWittGroup k →+ B :=
  QuotientAddGroup.lift (relations k) (FreeAbelianGroup.lift f) (by
    rw [relations, AddSubgroup.closure_le]
    intro x hx
    change FreeAbelianGroup.lift f x = 0
    cases (show Relation k x from hx) with
    | equiv X Y e => simp [h.equiv X Y e]
    | product X Y Z p => simp [h.add X Y Z p]
    | center A T => simp [h.zero A T])

@[simp] theorem descend_classOf (f : Model k → B) (h : IsInvariant f) (X : Model k) :
    descend f h (classOf X) = f X := FreeAbelianGroup.lift_apply_of f X

@[ext] theorem hom_ext {f g : SuperWittGroup k →+ B} (h : ∀ X, f (classOf X) = g (classOf X)) :
    f = g := by
  have he : f.comp (QuotientAddGroup.mk' (relations k)) =
      g.comp (QuotientAddGroup.mk' (relations k)) := FreeAbelianGroup.lift_ext _ _ h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (relations k) x
  exact DFunLike.congr_fun he y

/-- Existence and uniqueness of the additive extension of an invariant. -/
theorem existsUnique_descend (f : Model k → B) (h : IsInvariant f) :
    ∃! F : SuperWittGroup k →+ B, ∀ X, F (classOf X) = f X :=
  ⟨descend f h, descend_classOf f h, fun _ eq => hom_ext fun X =>
    (eq X).trans (descend_classOf f h X).symm⟩

end SuperWitt
end CatLib
