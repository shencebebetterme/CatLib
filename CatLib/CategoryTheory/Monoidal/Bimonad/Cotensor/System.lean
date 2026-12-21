/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:24:52 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Create

/-! # Tensor-stable cotensor equalizers -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}
open Limits Induced LaxCentralCoalgebra
variable [ComonObj H]

/-- The preservation assumption of Lemma 6.3, for a single functor. -/
def PreservesCoreflexive {D : Type*} [Category* D] (F : C ⥤ D) : Prop :=
  ∀ {A B : C} (f g : A ⟶ B) [IsCoreflexivePair f g], PreservesLimit (parallelPair f g) F

structure Cotensor (H : C) [ComonObj H] where
  r : LaxCentralCoalgebra H
  comm : Δ[H] ≫ r.s H = Δ[H]
  p : ∀ M N : Comodule H, r.Product M N
  left : ∀ (X : C) (M N : Comodule H),
    PreservesLimit (parallelPair (r.first M N) (second M N)) (tensorLeft X)
  right : ∀ (X : C) (M N : Comodule H),
    PreservesLimit (parallelPair (r.first M N) (second M N)) (tensorRight X)

namespace Cotensor

theorem mono_left_twice {A B : C} (X Y : C) (f : A ⟶ B) [Mono ((X ⊗ Y) ◁ f)] :
    Mono (X ◁ Y ◁ f) := by
  have t : (α_ X Y A).hom ≫ X ◁ Y ◁ f = (X ⊗ Y) ◁ f ≫ (α_ X Y B).hom :=
    (associator_naturality_right X Y f).symm
  rw [← Iso.eq_inv_comp] at t
  rw [t]
  infer_instance

def ofCoreflexive [HasCoreflexiveEqualizers C] (r : LaxCentralCoalgebra H)
    (h : Δ[H] ≫ r.s H = Δ[H]) (l : ∀ X, PreservesCoreflexive (tensorLeft (C := C) X))
    (t : ∀ X, PreservesCoreflexive (tensorRight (C := C) X)) : Cotensor H where
  r := r
  comm := h
  left X M N := l X _ _
  right X M N := t X _ _
  p M N := by
    let f := r.first M N
    let g := second M N
    have := l H f g
    have := l (H ⊗ H) f g
    have : Mono ((H ⊗ H) ◁ equalizer.ι f g) := mono_of_isLimit_fork
      (isLimitForkMapOfIsLimit (tensorLeft (H ⊗ H)) (equalizer.condition f g)
        (equalizerIsEqualizer f g))
    have := mono_left_twice H H (equalizer.ι f g)
    exact r.create h M N _ (equalizer.condition f g) (equalizerIsEqualizer f g)

variable (S : Cotensor H) (M N : Comodule H)

abbrev obj := (S.p M N).obj
abbrev i : (S.obj M N).A ⟶ M.A ⊗ N.A := (S.p M N).incl

instance left_mono (X : C) : Mono (X ◁ S.i M N) := by
  have := S.left X M N
  exact mono_of_isLimit_fork
    (isLimitForkMapOfIsLimit (tensorLeft X) (S.p M N).condition (S.p M N).limit)

instance right_mono (X : C) : Mono (S.i M N ▷ X) := by
  have := S.right X M N
  exact mono_of_isLimit_fork
    (isLimitForkMapOfIsLimit (tensorRight X) (S.p M N).condition (S.p M N).limit)

instance left_left (X Y : C) : Mono (X ◁ Y ◁ S.i M N) :=
  mono_left_twice X Y _

instance right_right (X Y : C) : Mono (S.i M N ▷ X ▷ Y) := by
  rw [whiskerRight_tensor_symm]
  infer_instance

theorem cotensorable : S.r.Cotensorable :=
  fun X Y => ⟨⟨⟨_,(S.p X Y).limit⟩⟩,S.left H X Y⟩

end Cotensor
end CatLib.Bimonad
