/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:59:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.GentleFunctor
public import CatLib.CategoryTheory.Monoidal.MultiplicativeCategory
public import Mathlib.CategoryTheory.CodiscreteCategory

/-! # Units as gentle strong multiplicative functors from a point

Kock, [*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349),
Corollary 5.2, including the statement on multiplicative natural isomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

/-- The strictly associative tensor on the one-object one-arrow category. -/
def pointTensor : TensorReassociation (Codiscrete Unit) where
  tensor _ _ := ⟨()⟩
  map _ _ := ()
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl
  α _ _ _ := ()
  naturality _ _ _ := rfl

variable {C : Type*} [Category* C] (A : TensorReassociation C) {I J : C}

/-- The functor picking a single object. -/
abbrev pointFunctor (I : C) : Codiscrete Unit ⥤ C := (Functor.const _).obj I

/-- Strong multiplicative structure and gentleness on a functor from a point. -/
structure GentlePoint (I : C) where
  comparison : pointTensor.Comparison A (pointFunctor I)
  gentle : A.Gentle (pointFunctor I)

variable {A}

/-- The multiplication is precisely the tensorator at the point. -/
def GentlePoint.toUnit (P : A.GentlePoint I) : A.Saavedra I where
  mul := P.comparison.μ ⟨()⟩ ⟨()⟩
  left := (P.gentle.cancellable ⟨()⟩).1.some
  right := (P.gentle.cancellable ⟨()⟩).2.some

variable [A.Coherent]

/-- Associativity of the comparison comes from cancellation and the pentagon. -/
def Saavedra.toPoint (S : A.Saavedra I) : A.GentlePoint I where
  comparison := {
    μ _ _ := S.mul
    natural _ _ := by
      change A.map (𝟙 I) (𝟙 I) ≫ S.mul.hom = S.mul.hom ≫ 𝟙 I
      rw [A.map_id, Category.id_comp, Category.comp_id]
    assoc _ _ _ := by
      change A.right S.mul.hom I ≫ S.mul.hom ≫ 𝟙 I =
        A.α I I I ≫ A.left I S.mul.hom ≫ S.mul.hom
      rw [Category.comp_id, A.unit_associative_assoc Coherent.iso Coherent.pent S.mul
        S.left S.right] }
  gentle := (A.gentle_iff _ ⟨()⟩).2 ⟨⟨S.left⟩, ⟨S.right⟩⟩

variable (A I) in
/-- Kock 5.2 on objects. -/
def pointEquiv : A.Saavedra I ≃ A.GentlePoint I where
  toFun := Saavedra.toPoint
  invFun := GentlePoint.toUnit
  left_inv _ := Saavedra.ext rfl
  right_inv P := by
    obtain ⟨p, h⟩ := P
    have he : (GentlePoint.mk p h).toUnit.toPoint.comparison = p := by
      apply Comparison.ext
      rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩
      rfl
    exact GentlePoint.mk.injEq .. |>.mpr he

/-- Kock 5.2 on arrows. The multiplicative natural isomorphism is required
to have the prescribed component. -/
theorem Saavedra.compatible_iff_point (S : A.Saavedra I) (T : A.Saavedra J) (f : I ⟶ J) :
    S.Compatible T f ↔ ∃ e : pointFunctor I ≅ pointFunctor J, e.hom.app ⟨()⟩ = f ∧
      ∀ X Y, (S.toPoint.comparison.μ X Y).hom ≫ e.hom.app (pointTensor.tensor X Y) =
        A.map (e.hom.app X) (e.hom.app Y) ≫ (T.toPoint.comparison.μ X Y).hom := by
  constructor
  · intro h
    have := (tensorCancellable_iff_isIso S.toLR T.toLR f).1 h.cancel
    refine ⟨NatIso.ofComponents (fun _ => asIso f) ?_, rfl, fun _ _ => h.mul⟩
    intro X Y g
    change 𝟙 I ≫ f = f ≫ 𝟙 J
    rw [Category.id_comp, Category.comp_id]
  · rintro ⟨e, rfl, h⟩
    exact ⟨S.tensorCancellable _, h ⟨()⟩ ⟨()⟩⟩

end CatLib.TensorReassociation
