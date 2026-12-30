/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:47:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossingCore
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # Tensor conjugation by an invertible object

The counit of tensoring by an inverse gives a natural crossing.
It specifies both structure isomorphisms without a choice of rigid
structure on the ambient monoidal category.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsTensorInvertible
open CategoryTheory MonoidalCategory FactorTransport FactorTrees
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [MonoidalCategory C] {m : C} (h : IsTensorInvertible m)

/-- The monoidal functor sending `X` to `(m ⊗ X) ⊗ m⁻¹`. -/
def conjugation : C ⥤ C := tensorLeft m ⋙ tensorRight h.choose

instance : h.conjugation.IsEquivalence := by
  let := h.isEquivalence_tensorLeft
  have i : IsTensorInvertible h.choose := ⟨m,h.choose_spec.2,h.choose_spec.1⟩
  let := i.isEquivalence_tensorRight
  unfold conjugation
  infer_instance

def conjugationIso (X : C) : h.conjugation.obj X ⊗ m ≅ m ⊗ X :=
  (tensorRightEquivalenceOfInverse h.choose_spec.1.some h.choose_spec.2.some).counitIso.app (m ⊗ X)

theorem conjugation_natural {X Y : C} (f : X ⟶ Y) :
    Intertwines (h.conjugationIso X) (h.conjugationIso Y) (h.conjugation.map f) f :=
  (tensorRightEquivalenceOfInverse h.choose_spec.1.some h.choose_spec.2.some).counitIso.hom.naturality
    (m ◁ f)

open Intertwines in
def conjugationCore : h.conjugation.CoreMonoidal := by
  let := h.isEquivalence_tensorRight
  exact crossingCore h.conjugation (𝟭 C) m h.conjugationIso h.conjugation_natural
    (comparison (h.conjugationIso _) (unit m))
    (fun X Y => comparison (h.conjugationIso _) (stack (h.conjugationIso X) (h.conjugationIso Y)))
    (comparison_square _ _) (fun _ _ => comparison_square _ _)

instance : h.conjugation.Monoidal := h.conjugationCore.toMonoidal

theorem conjugation_tensor (X Y : C) :
    Intertwines (stack (h.conjugationIso X) (h.conjugationIso Y))
      (h.conjugationIso (X ⊗ Y)) (μ h.conjugation X Y) (𝟙 _) := by
  let := h.isEquivalence_tensorRight
  let t := stack (h.conjugationIso X) (h.conjugationIso Y)
  have q := Intertwines.comparison_square (h.conjugationIso (X ⊗ Y)) t
  unfold Intertwines at *
  rw [whiskerLeft_id, Category.comp_id] at q ⊢
  change (Intertwines.comparison (h.conjugationIso _) t).inv ▷ _ ≫ _ = t.hom
  rw [← q,← Category.assoc,← comp_whiskerRight,Iso.inv_hom_id,id_whiskerRight,Category.id_comp]

end CatLib.IsTensorInvertible
