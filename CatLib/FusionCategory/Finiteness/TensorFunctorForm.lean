/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:05:19 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.FieldFunctor
public import CatLib.FusionCategory.Finiteness.MultifusionForm

/-!
# Tensor functors over number fields (EGNO 9.1.8)

The monoidal natural isomorphism in the gauge argument gives the
comparison square between the given functor and the descended functor.
Both sides of the square are the split multifusion forms constructed
over a single number field.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory Semisimple
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace TensorFunctorDefinedOver

variable {k : Type*} [Field k] [CharZero k] {C D : Type*} [Category* C] [Category* D]
    [MultifusionCategory k C] [MultifusionCategory k D] {K : IntermediateField ℚ k}
    {P : AlgebraicTensorCoordinates k C} {Q : AlgebraicTensorCoordinates k D}
    {F : C ⥤ D} [F.Additive] [F.Linear k] {H : ImageFrames k F}
    [n : F.Monoidal] (h : TensorFunctorDefinedOver P Q F H n K)

/-- The underlying natural isomorphism is the gauge evaluated on the
original object of each frame. -/
def comparisonIso (e : F ≅ F) :
    Framed.forget K C ⋙ F ≅ h.functor ⋙ Framed.forget K D where
  hom := { app := fun X => e.hom.app X.obj
           naturality := fun {_ _} f => e.hom.naturality f.val }
  inv := { app := fun X => e.inv.app X.obj
           naturality := fun {_ _} f => e.inv.naturality f.val }
  hom_inv_id := by ext X; exact e.hom_inv_id_app X.obj
  inv_hom_id := by ext X; exact e.inv_hom_id_app X.obj

/-- The comparison square commutes by a monoidal natural isomorphism. -/
theorem comparisonIso_monoidal (p : P.DefinedOver K) (q : Q.DefinedOver K)
    (m : F.Monoidal) (e : F ≅ F) (he : Compatible (tensorator F m) (tensorator F n) e) :
    letI := p.monoidal
    letI := q.monoidal
    letI := p.forgetMonoidal
    letI := q.forgetMonoidal
    letI := h.monoidal (n := n) p q
    letI := m
    (h.comparisonIso (n := n) e).hom.IsMonoidal := by
  let := p.monoidal
  let := q.monoidal
  let := p.forgetMonoidal
  let := q.forgetMonoidal
  let := h.monoidal (n := n) p q
  let := m
  apply isMonoidal_of_tensor
  intro X Y
  change ((tensorator F m).atPair X.obj Y.obj ≫ F.map (𝟙 _)) ≫ e.hom.app (X.obj ⊗ Y.obj) =
    (e.hom.app X.obj ⊗ₘ e.hom.app Y.obj) ≫ 𝟙 _ ≫ (tensorator F n).atPair X.obj Y.obj
  rw [F.map_id,Category.comp_id,Category.id_comp]
  exact he X.obj Y.obj

end TensorFunctorDefinedOver

universe u
/-- Simultaneous descent of a tensor functor and its two multifusion
categories. The strong monoidal functors `J` and `L` identify the original
categories as scalar extensions, and the last isomorphism identifies the
given functor with the extension of the functor `G` over `K`. -/
theorem exists_numberField_tensorFunctor_form (k : Type u) [Field k] [CharZero k]
    [IsAlgClosed k] {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [MultifusionCategory k C] [MultifusionCategory k D]
    (F : C ⥤ D) [F.Additive] [F.Linear k] [m : F.Monoidal] :
    ∃ K : IntermediateField ℚ k, NumberField K ∧
      ∃ (A B : Type (u+1)) (_ : Category.{u} A) (_ : Category.{u} B)
        (_ : MultifusionCategory K A) (_ : MultifusionCategory K B)
        (J : A ⥤ C) (L : B ⥤ D) (G : A ⥤ B) (_ : J.Monoidal) (_ : L.Monoidal) (_ : G.Monoidal),
        IsSplit K A ∧ IsSplit K B ∧ J.Additive ∧ L.Additive ∧ IsScalarExtension K J ∧
        IsScalarExtension K L ∧ G.Additive ∧ G.Linear K ∧
        ∃ e : J ⋙ F ≅ G ⋙ L, e.hom.IsMonoidal := by
  obtain ⟨K,nf,P,Q,H,n,p,q,h,e,he⟩ := exists_numberField_tensorFunctor k F m
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let := n
  exact ⟨K,nf,Framed K C,Framed K D,inferInstance,inferInstance,p.multifusion,q.multifusion,
    Framed.forget K C,Framed.forget K D,h.functor,p.forgetMonoidal,q.forgetMonoidal,h.monoidal (n := n) p q,
    Framed.split K C,Framed.split K D,inferInstance,inferInstance,Framed.scalarExtension K C,
    Framed.scalarExtension K D,h.additive,h.linear,h.comparisonIso (n := n) e,h.comparisonIso_monoidal p q m e he⟩

end CatLib.DavydovYetter
