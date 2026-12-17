/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:35:23 +08:00
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.End

/-! # Tensor automorphisms of the identity

The coefficient group for lifting an outer tensor action is `Aut⊗(𝟭 C)`.
Whiskering on the left by a tensor equivalence `F : C ≌ D` identifies
`Aut⊗(𝟭 D)` with the monoidal natural automorphisms of `F.functor`.
This realizes transport of coefficients by conjugation.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [MonoidalCategory C]

/-- Monoidal natural automorphisms of `𝟭 C` inside all natural automorphisms. -/
def tensorAutSubgroup : Subgroup (Aut (𝟭 C)) where
  carrier := {a | a.asIso.hom.IsMonoidal}
  one_mem' := inferInstanceAs (NatTrans.IsMonoidal (𝟙 (𝟭 C)))
  mul_mem' := by
    intro a b ha hb
    have : a.asIso.hom.IsMonoidal := ha
    have : b.asIso.hom.IsMonoidal := hb
    exact inferInstanceAs ((b.asIso.hom ≫ a.asIso.hom).IsMonoidal)
  inv_mem' := by
    intro a ha
    have : a.asIso.hom.IsMonoidal := ha
    exact inferInstanceAs (a.asIso.inv.IsMonoidal)

/-- The abelian coefficient group `Aut⊗(𝟭 C)`. -/
abbrev TensorIdentityAut := ↥(tensorAutSubgroup C)

namespace TensorIdentityAut

variable {C} {D : Type*} [Category* D] [MonoidalCategory D]

/-- Component at an object `X`. -/
def app (s : TensorIdentityAut C) (X : C) : X ⟶ X := s.val.asIso.hom.app X

instance (s : TensorIdentityAut C) : s.val.asIso.hom.IsMonoidal := s.property

instance (s : TensorIdentityAut C) (X : C) : IsIso (s.app X) :=
  inferInstanceAs (IsIso (s.val.asIso.hom.app X))

@[ext] theorem ext {s t : TensorIdentityAut C} (h : ∀ X, s.app X = t.app X) : s = t :=
  Subtype.ext (Aut.ext (Iso.ext (NatTrans.ext (funext h))))

@[reassoc] theorem naturality (s : TensorIdentityAut C) {X Y : C} (f : X ⟶ Y) :
    f ≫ s.app Y = s.app X ≫ f :=
  s.val.asIso.hom.naturality f

/-- Naturality of one automorphism at a component of another implies commutativity. -/
instance : CommGroup (TensorIdentityAut C) where
  __ := (inferInstance : Group (tensorAutSubgroup C))
  mul_comm s t := ext fun X => s.naturality (t.app X)

@[simp] theorem one_app (X : C) : (1 : TensorIdentityAut C).app X = 𝟙 X := rfl

theorem mul_app (s t : TensorIdentityAut C) (X : C) :
    (s*t).app X = s.app X ≫ t.app X := by
  rw [mul_comm]
  rfl

@[reassoc (attr := simp)] theorem app_inv (s : TensorIdentityAut C) (X : C) :
    s.app X ≫ (s⁻¹).app X = 𝟙 X := by rw [← mul_app, mul_inv_cancel, one_app]

@[reassoc (attr := simp)] theorem inv_app (s : TensorIdentityAut C) (X : C) :
    (s⁻¹).app X ≫ s.app X = 𝟙 X := by rw [← mul_app, inv_mul_cancel, one_app]

omit [MonoidalCategory C] in
/-- Components on the essential image of an equivalence determine a natural automorphism. -/
theorem ext_of_equivalence (e : C ≌ D) {s t : TensorIdentityAut D}
    (h : ∀ X, s.app (e.functor.obj X) = t.app (e.functor.obj X)) : s = t := by
  apply ext
  intro Y
  apply (cancel_epi (e.counitIso.hom.app Y)).mp
  erw [s.naturality (e.counitIso.hom.app Y), t.naturality (e.counitIso.hom.app Y)]
  exact congrArg (· ≫ _) (h (e.inverse.obj Y))

variable (e : C ≌ D) [e.functor.Monoidal]

/-- Extend a monoidal automorphism of `F` along an equivalence, by conjugating
`s_(F⁻¹ Y)` with the counit `F(F⁻¹ Y) ≅ Y`. -/
def ofEquivalence (s : e.functor ≅ e.functor) [s.hom.IsMonoidal] : TensorIdentityAut D := by
  let := e.inverseMonoidal
  let : e.counitIso.hom.IsMonoidal := inferInstanceAs e.counit.IsMonoidal
  exact ⟨Aut.of (e.counitIso.symm ≪≫ Functor.isoWhiskerLeft e.inverse s ≪≫ e.counitIso),
    inferInstanceAs ((e.counitIso.inv ≫ Functor.whiskerLeft e.inverse s.hom ≫ e.counitIso.hom).IsMonoidal)⟩

/-- Restricting the extension to `F X` recovers the original component. -/
@[simp] theorem ofEquivalence_app (s : e.functor ≅ e.functor) [s.hom.IsMonoidal] (X : C) :
    (ofEquivalence e s).app (e.functor.obj X) = s.hom.app X := by
  change e.counitIso.inv.app _ ≫ s.hom.app (e.inverse.obj _) ≫ e.counitIso.hom.app _ = _
  have eq : e.counitIso.inv.app (e.functor.obj X) = e.functor.map (e.unit.app X) := by
    apply (cancel_mono (e.counitIso.hom.app _)).mp
    rw [Iso.inv_hom_id_app]
    exact (e.functor_unit_comp X).symm
  erw [eq, ← Category.assoc, s.hom.naturality (e.unit.app X), Category.assoc, ← eq, Iso.inv_hom_id_app,
    Category.comp_id]
  rfl

/-- Two monoidal isomorphisms with a common target equivalence differ by a
unique monoidal automorphism of the identity on the codomain. -/
def difference {F : C ⥤ D} [F.Monoidal] (s t : F ≅ e.functor)
    [s.hom.IsMonoidal] [t.hom.IsMonoidal] : TensorIdentityAut D :=
  letI : (t.symm ≪≫ s).hom.IsMonoidal := inferInstanceAs ((t.inv ≫ s.hom).IsMonoidal)
  ofEquivalence e (t.symm ≪≫ s)

theorem difference_app {F : C ⥤ D} [F.Monoidal] (s t : F ≅ e.functor)
    [s.hom.IsMonoidal] [t.hom.IsMonoidal] (X : C) :
    s.hom.app X = t.hom.app X ≫ (difference e s t).app (e.functor.obj X) := by
  rw [difference, ofEquivalence_app]
  exact (Iso.hom_inv_id_app_assoc t _ _).symm

/-- Transport an identity automorphism along `F`, characterized by
`(F ⋅ s)_(F X) = F.map (s_X)`. -/
def transport (s : TensorIdentityAut C) : TensorIdentityAut D :=
  let i := e.functor.leftUnitor.symm ≪≫ Functor.isoWhiskerRight s.val.asIso e.functor ≪≫ e.functor.leftUnitor
  letI : i.hom.IsMonoidal := inferInstanceAs ((e.functor.leftUnitor.inv ≫
    Functor.whiskerRight s.val.asIso.hom e.functor ≫ e.functor.leftUnitor.hom).IsMonoidal)
  ofEquivalence e i

@[simp] theorem transport_app (s : TensorIdentityAut C) (X : C) :
    (transport e s).app (e.functor.obj X) = e.functor.map (s.app X) := by
  rw [transport, ofEquivalence_app]
  change 𝟙 _ ≫ e.functor.map (s.app X) ≫ 𝟙 _ = _
  simp

/-- Natural isomorphisms of equivalences induce identical transport. -/
theorem transport_congr {f : C ≌ D} [f.functor.Monoidal] (i : e.functor ≅ f.functor)
    (s : TensorIdentityAut C) : transport e s = transport f s := by
  apply ext_of_equivalence f
  intro X
  apply (cancel_epi (i.hom.app X)).mp
  rw [(transport e s).naturality (i.hom.app X), transport_app, transport_app, i.hom.naturality]

/-- The inverse transport undoes conjugation. -/
theorem transport_cancel (f : D ≌ C) [f.functor.Monoidal] (i : e.functor ⋙ f.functor ≅ 𝟭 C)
    (s : TensorIdentityAut C) : transport f (transport e s) = s := by
  apply ext
  intro X
  apply (cancel_epi (i.hom.app X)).mp
  have hh := i.hom.naturality (s.app X)
  change f.functor.map (e.functor.map (s.app X)) ≫ i.hom.app X = i.hom.app X ≫ s.app X at hh
  erw [(transport f (transport e s)).naturality (i.hom.app X)]
  exact (congrArg (· ≫ i.hom.app X) (show (transport f (transport e s)).app
    (f.functor.obj (e.functor.obj X)) = f.functor.map (e.functor.map (s.app X)) by simp)).trans hh

/-- Conjugation by a tensor equivalence gives an isomorphism of coefficient groups. -/
def transportEquiv : TensorIdentityAut C ≃* TensorIdentityAut D := by
  let := e.inverseMonoidal
  let : e.symm.functor.Monoidal := inferInstanceAs e.inverse.Monoidal
  exact {
    toFun := transport e
    invFun := transport e.symm
    left_inv := transport_cancel e e.symm e.unitIso.symm
    right_inv := transport_cancel e.symm e e.counitIso
    map_mul' := fun s t => ext_of_equivalence e fun X => by
      rw [transport_app, mul_app, e.functor.map_comp, mul_app, transport_app, transport_app] }

end TensorIdentityAut
end CatLib
