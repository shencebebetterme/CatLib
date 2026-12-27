/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:29:09 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.RelativeCenterCriterion
public import CatLib.FusionCategory.SuperWitt.RelativeProduct

/-!
# A common stabilization for equal super-Witt classes

Multiplying `X` by the relative center of `Y` gives an ambient category
containing `Y` over super vector spaces. The centralizer of this copy of
`Y` has class `[X] - [Y]`, so equality of the classes makes it another
relative center. Both products thus have the very same target.

This proves the stabilization criterion of quantum-topology 4934c65,
R0765, copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
section
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z : Model k}

/-- Composition of embeddings carrying the symmetric centers onto each other. -/
def Subcategory.trans (a : Subcategory X Y) (b : Subcategory Y Z) : Subcategory X Z where
  j := a.j.trans b.j
  compatible W := by
    rw [← b.compatible]
    constructor
    · rintro ⟨V,⟨e⟩⟩
      obtain ⟨U,⟨t⟩⟩ := (a.compatible _).mp ((X.base.F ⋙ a.j.F).obj_mem_essImage V)
      exact ⟨U,⟨b.j.F.mapIso t ≪≫ e⟩⟩
    · rintro ⟨V,⟨e⟩⟩
      obtain ⟨U,⟨t⟩⟩ := (a.compatible _).mpr (Y.base.F.obj_mem_essImage V)
      exact ⟨U,⟨b.j.F.mapIso t ≪≫ e⟩⟩

namespace Product
variable (p : Product X Y Z)

/-- Change the presentation of a factor. -/
def precomposeRight {T : Model k} (e : LinearBraidedEquivalence k T.C Y.C) : Product X T Z where
  left := p.left
  right := LinearBraidedEmbedding.trans
    { F := e.equiv.functor, ff := e.equiv.fullyFaithfulFunctor } p.right
  centralizer W := by
    change (e.equiv.functor ⋙ p.right.F).essImage W ↔ _
    rw [Functor.essImage_comp_of_essSurj,p.centralizer]
  base_transparent := p.base_transparent

variable [Fintype (SimpleClass Z.C)]

/-- The left factor carries its center onto the ambient center. -/
def leftSubcategory : Subcategory X Z where
  j := p.left
  compatible W := by
    rw [← FusionImage.property k (X.base.F ⋙ p.left.F) (X.base.ff.comp p.left.ff),
      ← p.intersection,p.intersection_eq_center,Z.base_mem]

/-- Interchange the complementary factors, with the transparency condition
for the other embedding supplied by the double centralizer theorem. -/
def swap : Product Y X Z where
  left := p.right
  right := p.left
  centralizer W := by
    rw [← show p.L.property W ↔ _ from FusionImage.property k p.left.F p.left.ff W,
      ← p.reverse_centralizer]
    exact FusionImage.centralizer_property k p.right.F p.right.ff W
  base_transparent V := by
    let U := p.right.F.obj (Y.base.F.obj V)
    have l : p.L.property U := by
      rw [← p.reverse_centralizer,FusionImage.centralizer_property]
      exact fun T => (p.right.centralizes T _).mpr
        (((Y.base.transparent _).mp (Y.base.F.obj_mem_essImage V) T).symm)
    have r : p.R.property U := (FusionImage.property _ _ _ _).mpr (p.right.F.obj_mem_essImage _)
    apply (Z.base.transparent _).mp
    rw [← Z.base_mem, ← p.intersection_eq_center, ClosedSimpleClasses.property_inf]
    exact ⟨l,r⟩

end Product

/-- The usual relation, allowing independently chosen centers and
braided-equivalent target categories. -/
def StablyEquivalent (X Y : Model k) : Prop :=
  ∃ U V Z W : Model k, IsRelativeCenter U ∧ IsRelativeCenter V ∧
    Nonempty (Product X U Z) ∧ Nonempty (Product Y V W) ∧
    Nonempty (LinearBraidedEquivalence k Z.C W.C)

/-- Stabilization by relative centers preserves super-Witt classes. -/
theorem eq_of_stabilization {U V : Model k} (a : IsRelativeCenter U) (b : IsRelativeCenter V)
    {W : Model k} (p : Product X U Z) (q : Product Y V W)
    (e : LinearBraidedEquivalence k Z.C W.C) : classOf X = classOf Y := by
  have h := p.add.trans ((of_equivalence (X:=Z) (Y:=W) e).trans q.add.symm)
  rwa [a.zero,b.zero,add_zero,add_zero] at h

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (X Y : Model k)

/-- Equality is equivalent to a single common stabilization. The first
center can be fixed in advance as the relative center of the second model. -/
theorem class_eq_iff_stabilization :
    classOf X = classOf Y ↔
      ∃ (B : Type (u+1)) (_ : Category.{u} B) (_ : FusionCategory k B) (T : Over k B) (Z : Model k),
        Nonempty (Product X Y.toOver.center Z) ∧ Nonempty (Product Y T.center Z) := by
  constructor
  · intro h
    obtain ⟨Z,⟨p⟩⟩ := exists_product X Y.toOver.center
    let := SimpleClass.fintype k Z.C
    let := SimpleClass.fintype k Y.toOver.center.C
    let a := Y.centerProduct.leftSubcategory.trans p.swap.leftSubcategory
    have z := a.add.trans p.add.symm
    rw [h,center_zero] at z
    obtain ⟨B,c,f,T,⟨e⟩⟩ :=
      (class_eq_zero_iff_isRelativeCenter a.complement).mp (add_left_cancel z)
    exact ⟨B,c,f,T,Z,⟨p⟩,⟨a.product.precomposeRight e.symm⟩⟩
  · rintro ⟨B,c,f,T,Z,⟨p⟩,⟨q⟩⟩
    have h := p.add.trans q.add.symm
    rwa [center_zero,center_zero,add_zero,add_zero] at h

/-- The relative-center definition agrees with equality in the group
presented by equivalences, products and centers. -/
theorem class_eq_iff_stablyEquivalent : classOf X = classOf Y ↔ StablyEquivalent X Y := by
  constructor
  · intro h
    obtain ⟨B,c,f,T,Z,p,q⟩ := (class_eq_iff_stabilization X Y).mp h
    exact ⟨Y.toOver.center,T.center,Z,Z,⟨Y.C,inferInstance,inferInstance,Y.toOver,⟨.refl⟩⟩,
      ⟨B,c,f,T,⟨.refl⟩⟩,p,q,⟨.refl⟩⟩
  · rintro ⟨U,V,Z,W,a,b,⟨p⟩,⟨q⟩,⟨e⟩⟩
    exact eq_of_stabilization a b p q e

end CatLib.SuperWitt
