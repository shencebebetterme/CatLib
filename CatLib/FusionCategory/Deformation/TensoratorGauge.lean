/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:03:46 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.TensoratorEquations

/-!
# Transport of tensorators and gauge equivalence

Transport along an ordinary natural isomorphism gives an actual strong monoidal
structure. Two structures over a fixed functor are related by a monoidal
natural isomorphism precisely when they lie in the same `Aut(F)`-orbit.
-/

@[expose] public section
noncomputable section

namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F G H : C ⥤ D}

/-- Coherence of an isomorphism with the indicated two comparisons. -/
def Compatible (s : TwoCochain F) (t : TwoCochain G) (e : F ≅ G) : Prop :=
  ∀ X Y, s.atPair X Y ≫ e.hom.app (X ⊗ Y) =
    (e.hom.app X ⊗ₘ e.hom.app Y) ≫ t.atPair X Y

namespace Compatible
variable {s : TwoCochain F} {t : TwoCochain G} {u : TwoCochain H} {e : F ≅ G} {f : G ≅ H}

theorem refl (s : TwoCochain F) : Compatible s s (Iso.refl _) := by
  intro X Y
  simp

theorem symm (h : Compatible s t e) : Compatible t s e.symm := by
  intro X Y
  apply (cancel_mono (e.hom.app (X ⊗ Y))).mp
  rw [Category.assoc, Category.assoc, h]
  simp [tensorHom_comp_tensorHom_assoc]

theorem trans (h : Compatible s t e) (g : Compatible t u f) : Compatible s u (e ≪≫ f) := by
  intro X Y
  simp only [Iso.trans_hom, NatTrans.comp_app, ← tensorHom_comp_tensorHom]
  rw [← Category.assoc, h, Category.assoc, g, Category.assoc]

theorem transport (m : F.Monoidal) (i : F ≅ G) :
    Compatible (tensorator F m) (tensorator G (@Functor.Monoidal.transport _ _ _ _ _ _ F G m i)) i := by
  let := m
  intro X Y
  change Functor.LaxMonoidal.μ F X Y ≫ i.hom.app (X ⊗ Y) =
    (i.hom.app X ⊗ₘ i.hom.app Y) ≫ (i.inv.app X ⊗ₘ i.inv.app Y) ≫
    Functor.LaxMonoidal.μ F X Y ≫ i.hom.app (X ⊗ Y)
  simp [tensorHom_comp_tensorHom_assoc]

theorem isMonoidal [m : F.Monoidal] [n : G.Monoidal]
    (h : Compatible (tensorator F m) (tensorator G n) e) : e.hom.IsMonoidal :=
  isMonoidal_of_tensor e.hom h

end Compatible

namespace TensoratorSpace

/-- A chosen strong monoidal structure realizing the comparison. -/
@[instance_reducible] def structureOf (x : TensoratorSpace F) : F.Monoidal := x.property.choose

theorem structureOf_spec (x : TensoratorSpace F) : tensorator F (structureOf x) = x.val :=
  x.property.choose_spec

/-- Transport the comparison along a natural isomorphism. -/
def transport (x : TensoratorSpace F) (e : F ≅ G) : TensoratorSpace G := by
  letI := structureOf x
  exact ⟨_, Functor.Monoidal.transport e, rfl⟩

theorem compatible_transport (x : TensoratorSpace F) (e : F ≅ G) :
    Compatible x.val (transport x e).val e := by
  have h := Compatible.transport (structureOf x) e
  rw [structureOf_spec] at h
  exact h

/-- The usual equivalence relation on strong monoidal comparisons. -/
def gaugeSetoid (F : C ⥤ D) : Setoid (TensoratorSpace F) where
  r x y := ∃ e : F ≅ F, Compatible x.val y.val e
  iseqv := by
    constructor
    · exact fun x => ⟨_, Compatible.refl x.val⟩
    · rintro _ _ ⟨e, h⟩
      exact ⟨e.symm, h.symm⟩
    · rintro _ _ _ ⟨e, h⟩ ⟨f, g⟩
      exact ⟨e ≪≫ f, h.trans g⟩

/-- Transport by the inverse gauge gives the coordinates `(g ⊗ g) ≫ μ ≫ g⁻¹`. -/
def changeBasis (x : TensoratorSpace F) (g : (End F)ˣ) : TensoratorSpace F :=
  transport x (Aut.unitsEndEquivAut F g).asIso.symm

theorem changeBasis_app (x : TensoratorSpace F) (g : (End F)ˣ) (X Y : C) :
    (changeBasis x g).val.atPair X Y = (g.val.asHom.app X ⊗ₘ g.val.asHom.app Y) ≫
      x.val.atPair X Y ≫ g.inv.asHom.app (X ⊗ Y) := by
  conv_rhs => rw [← structureOf_spec x]
  rfl

theorem changeBasis_one (x : TensoratorSpace F) : changeBasis x 1 = x := by
  apply Subtype.ext
  ext X Y
  exact (changeBasis_app x 1 X Y).trans (by simp)

theorem gauge_iff (x y : TensoratorSpace F) :
    gaugeSetoid F y x ↔ ∃ g, changeBasis x g = y := by
  constructor
  · rintro ⟨e, h⟩
    let g := (Aut.unitsEndEquivAut F).symm (.of e)
    refine ⟨g, Subtype.ext ?_⟩
    ext X Y
    refine (changeBasis_app x g X Y).trans ?_
    change (e.hom.app X ⊗ₘ e.hom.app Y) ≫ x.val.atPair X Y ≫ e.inv.app (X ⊗ Y) = _
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  · rintro ⟨g, rfl⟩
    exact ⟨_, (compatible_transport x (Aut.unitsEndEquivAut F g).asIso.symm).symm⟩

end TensoratorSpace
end CatLib.DavydovYetter
