/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:12:00 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import CatLib.FusionCategory.Witt.Presentation

/-! # Change of scalars on the Witt group

Conjugating the scalar action preserves the tensor product, the braiding,
and the underlying center. Thus conjugation of representatives descends
to an additive map on Witt classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] (σ : k ≃+* k)

/-- The same braided category with scalar action `r • f = σ⁻¹(r) • f`. -/
abbrev Model.conjugate (X : Model k) : Model k := by
  letI := FusionCategory.conjugate (C := X.C) σ
  exact ofCategory k X.C X.nd

/-- A linear functor stays linear when both scalar actions are twisted by `σ`. -/
theorem conjugate_linear {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] (F : C ⥤ D) [F.Linear k] :
    letI := FusionCategory.conjugate (C := C) σ
    letI := FusionCategory.conjugate (C := D) σ
    F.Linear k := by
  exact @Functor.Linear.mk k _ C D _ _ _ _ (conjugateLinear σ) (conjugateLinear σ) F
    (fun f r => F.map_smul (σ.symm r) f)

/-- Conjugation preserves a linear braided equivalence. -/
def conjugateEquivalence {X Y : Model k} (e : LinearBraidedEquivalence k X.C Y.C) :
    LinearBraidedEquivalence k (X.conjugate σ).C (Y.conjugate σ).C where
  equiv := e.equiv
  braided := e.braided
  additive := e.additive
  linear := conjugate_linear σ e.equiv.functor

/-- Complementary tensor embeddings remain complementary under conjugation. -/
def Product.conjugate {X Y Z : Model k} (p : Product X Y Z) :
    Product (X.conjugate σ) (Y.conjugate σ) (Z.conjugate σ) where
  F := p.F
  G := p.G
  addF := p.addF
  addG := p.addG
  linF := conjugate_linear σ p.F
  linG := conjugate_linear σ p.G
  brF := p.brF
  brG := p.brG
  ff := p.ff
  gg := p.gg
  centralizer := p.centralizer

variable [IsAlgClosed k] [CharZero k]

/-- Conjugating a center and taking the center of the conjugate have
identical half-braidings and scalar actions on central morphisms. -/
def conjugateCenter (C : Type (u+1)) [Category.{u} C] [FusionCategory k C] :
    let Z := (center k C).conjugate σ
    letI := FusionCategory.conjugate (C := C) σ
    LinearBraidedEquivalence k Z.C (center k C).C := by
  let L := (center k C).fusion.toFusionCategory
  letI := FusionCategory.conjugate (C := C) σ
  let b := Center.instLinear_catLib (C := C) k
  let a := @conjugateLinear k _ (Center C) _ L σ
  refine @LinearBraidedEquivalence.mk k _ (Center C) (Center C) _ _ _ _ _ _ _ a _ b
    CategoryTheory.Equivalence.refl (inferInstanceAs (𝟭 (Center C)).Braided)
    (inferInstanceAs (𝟭 (Center C)).Additive) ?_
  refine @Functor.Linear.mk k _ (Center C) (Center C) _ _ _ _ a b _ ?_
  intro U V f r
  apply Center.ext
  rfl

/-- Scalar conjugation respects the three defining Witt relations. -/
theorem conjugate_invariant : IsInvariant (fun X : Model k => classOf (X.conjugate σ)) where
  equiv _ _ e := of_equivalence (conjugateEquivalence σ e)
  add _ _ _ p := (p.conjugate σ).add
  zero C _ _ := by
    let e := conjugateCenter σ C
    let := FusionCategory.conjugate (C := C) σ
    exact (of_equivalence (Y := center k C) e).trans (center_zero k C)

/-- The additive action of a field automorphism on Witt classes. -/
def conjugate : WittGroup k →+ WittGroup k :=
  descend _ (conjugate_invariant σ)

@[simp] theorem conjugate_classOf (X : Model k) :
    conjugate σ (classOf X) = classOf (X.conjugate σ) :=
  descend_classOf _ (conjugate_invariant σ) X

end CatLib.Witt
