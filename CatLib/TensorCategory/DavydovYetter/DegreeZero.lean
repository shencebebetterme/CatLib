/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:22:29 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Cocycles
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Central morphisms in degree zero

The first part of GHS Remark 3.7. The two coefficient faces compare
the two ways of moving the map past an object of the source.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]

variable (A B : RelativeCenter F)

/-- Zero-cochains are maps between the underlying coefficients. -/
def degreeZero : (A.1 ⟶ B.1) ≃ₗ[k] term k A B 0 where
  toFun f := ⟨fun _ => f ≫ (λ_ _).inv, True.intro⟩
  invFun t := t.val PUnit.unit ≫ (λ_ _).hom
  left_inv f := by simp
  right_inv t := by
    apply Subtype.ext
    funext w
    cases w
    change (t.val PUnit.unit ≫ (λ_ _).hom) ≫ (λ_ _).inv = _
    rw [assoc, Iso.hom_inv_id, comp_id]
  map_add' f g := by
    apply Subtype.ext
    funext w
    exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' r f := by
    apply Subtype.ext
    funext w
    change (r • f) ≫ (λ_ B.1).inv = r • (f ≫ (λ_ B.1).inv)
    rw [Linear.smul_comp]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem degreeZero_d (f : A.1 ⟶ B.1) (X : C) :
    differential A B (degreeZero k A B f).val (X, PUnit.unit) =
      ((A.2.β X).hom ≫ F.obj X ◁ f - f ▷ F.obj X ≫ (B.2.β X).hom) ≫
        (λ_ _).inv ▷ B.1 := by
  simp only [show (degreeZero k A B f).val = fun _ => f ≫ (λ_ B.1).inv from rfl,
    differential, prepend, remaining,
    Preadditive.sub_comp]
  apply congrArg₂ Sub.sub <;> monoidal

variable [LeftRigidCategory C] [RightRigidCategory D] (p : HopfDouble.Relative F)

theorem degreeZero_mem_cycles (f : A.1 ⟶ B.1) :
    degreeZero k A B f ∈ cycles k p A B 0 ↔
      ∀ X, f ▷ F.obj X ≫ (B.2.β X).hom = (A.2.β X).hom ≫ F.obj X ◁ f := by
  rw [mem_cycles]
  have e (X : C) : differential A B (degreeZero k A B f).val (X, PUnit.unit) = 0 ↔
      f ▷ F.obj X ≫ (B.2.β X).hom = (A.2.β X).hom ≫ F.obj X ◁ f := by
    rw [degreeZero_d, comp_eq_zero_iff_of_mono, sub_eq_zero, eq_comm]
  refine ⟨fun h X => (e X).mp (congrFun h _), fun h => ?_⟩
  funext ⟨X, u⟩
  exact (e X).mpr (h X)

/-- A central morphism gives a zero-cocycle. -/
def centralCycle : (A ⟶ B) →ₗ[k] cycles k p A B 0 :=
  ((degreeZero k A B).toLinearMap.comp ((RelativeCenter.forget F).mapLinearMap k (X := A) (Y := B))).codRestrict _
    (fun f => (degreeZero_mem_cycles k A B p f.f).mpr f.comm)

theorem centralCycle_bijective : Function.Bijective (centralCycle k A B p) := by
  constructor
  · intro f g e
    exact RelativeCenter.Hom.ext ((degreeZero k A B).injective (congrArg Subtype.val e))
  · rintro ⟨t, ht⟩
    obtain ⟨f, rfl⟩ := (degreeZero k A B).surjective t
    exact ⟨⟨f, (degreeZero_mem_cycles k A B p f).mp ht⟩, rfl⟩

/-- GHS Remark 3.7, with arbitrary central coefficients. -/
def zeroEquiv : (A ⟶ B) ≃ₗ[k] (complex k p A B).homology 0 :=
  (LinearEquiv.ofBijective _ (centralCycle_bijective k A B p)).trans
    (LinearEquiv.ofBijective _ (show Function.Bijective (classOf k p A B 0) from
      ⟨(injective_iff_map_eq_zero _).mpr (fun f h =>
        Subtype.ext ((CochainOf.zero_classOf_eq_zero _ (square k p A B) f).mp h)),
       classOf_surjective k p A B 0⟩))

theorem zeroEquiv_apply (f : A ⟶ B) :
    zeroEquiv k A B p f = classOf k p A B 0
      ⟨degreeZero k A B f.f, (degreeZero_mem_cycles k A B p f.f).mpr f.comm⟩ := rfl

end CatLib.DavydovYetter.Bar
