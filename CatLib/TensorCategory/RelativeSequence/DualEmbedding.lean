/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:24:00 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.DualRestriction

/-! # Fullness of the embedding of the dual of C -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
open Functor.LaxLeftLinear MonoidalOpposite

/-- A fully faithful module functor remains full on postcomposition. -/
theorem ModuleFunctor.postcompose_full {C L U : Type*} [Category* C] [Category* L]
    [Category* U] [MonoidalCategory C] [MonoidalLeftAction C L] [MonoidalLeftAction C U]
    (J : ModuleFunctor C L U) [J.toFunctor.Full] [J.toFunctor.Faithful] :
    (J.postcompose L).Full := by
  constructor
  intro X Y a
  let F := J.toFunctor
  let b : X.toFunctor ⟶ Y.toFunctor :=
    { app x := F.preimage (a.hom.app x)
      naturality := by
        intro x y f
        apply F.map_injective
        rw [F.map_comp,F.map_comp,F.map_preimage,F.map_preimage]
        exact a.hom.naturality f }
  have eq (x) : F.map (b.app x) = a.hom.app x := F.map_preimage _
  have comm : IsModuleNatTrans C b := by
    intro Z x
    apply F.map_injective
    apply (cancel_epi (μₗ F Z (X.toFunctor.obj x))).mp
    rw [F.map_comp,F.map_comp,eq,← Category.assoc,← Category.assoc,
      ← μₗ_naturality_right,eq,Category.assoc _ (μₗ F _ _)]
    exact a.comm Z x
  exact ⟨⟨b,comm⟩,ModuleFunctor.Hom.ext (NatTrans.ext (funext eq))⟩


namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}
variable {L W : Type*} [Category.{v} L] [Category.{v} W]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    {V : DeligneTensorProduct.{v,max (v+1) l} k L M W}
variable {D E Q U : Type*}
    [Category.{v} D] [Category.{v} E] [Category.{v} Q] [Category.{v} U]
    [FiniteTensorCategory k D] [FiniteTensorCategory k E] [FiniteTensorCategory k Q]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    [MonoidalLeftAction D L] [LinearModuleCategory D L k]
    [MonoidalLeftAction E U] [LinearModuleCategory E U k]
    {j : D ⥤ E} [j.Additive] [j.Monoidal] [IsTensorFunctor k j]
    {S : DeligneTensorProduct.{v,max (v+1) l} k Q L U}

/-- On the dual slice, evaluation by E commutes with C. Its restriction
along j is precisely evaluation by C-module endofunctors of L. -/
def EmbeddingModel (j : D ⥤ E) (S : DeligneTensorProduct.{v,max (v+1) l} k Q L U)
    (d : D ≌ DualModuleCategory C L k) : Prop :=
  ∃ (_ : MonoidalLeftAction C U) (J : ModuleFunctor C L U),
    Nonempty (J.toFunctor ≅ slice S) ∧
    ∃ F : E ⥤ ModuleFunctor C L U,
      (∀ x, Nonempty (F ⋙ ModuleFunctor.forget ⋙ (evaluation L U).obj x ≅
        actionRight E ((slice S).obj x))) ∧
      Nonempty (j ⋙ F ≅ d.functor ⋙ unmopFunctor _ ⋙
        (rightExactModuleFunctor C L L k).ι ⋙ J.postcompose L)

omit [IsAlgClosed k] [FiniteAbelianCategory k L] [FiniteAbelianCategory k U]
    [LinearModuleCategory C L k] [FiniteTensorCategory k D] [MonoidalLeftAction D L]
    [LinearModuleCategory D L k] [j.Additive] [j.Monoidal] [IsTensorFunctor k j] in
theorem EmbeddingModel.full {d : D ≌ DualModuleCategory C L k} (h : EmbeddingModel j S d)
    (nz : ∃ x : L, ¬ IsZero x) : j.Full := by
  obtain ⟨_,J,⟨u⟩,F,ev,⟨e⟩⟩ := h
  obtain ⟨x,hx⟩ := nz
  let R := actionRight E ((slice S).obj x)
  let := RingCategory.simpleUnit (C := E) k
  let : R.Additive := Functor.additive_of_preserves_binary_products _
  let : R.Faithful := faithful_of_detects_zero R
    (actionRight_detects_zero (C := E) _ (slice_nonzero hx))
  let : F.Faithful := by
    constructor
    intro X Y f g eq
    let H := ModuleFunctor.forget (C := C) ⋙ (evaluation L U).obj x
    let : (F ⋙ H).Faithful := Functor.Faithful.of_iso (ev x).some.symm
    exact (F ⋙ H).map_injective (congrArg (fun t => H.map t) eq)
  let : (slice S).Full := ⟨fun {x y} a => ⟨(sliceHom S x y).symm a,by
    rw [← sliceHom_apply,LinearEquiv.apply_symm_apply]⟩⟩
  let : (slice S).Faithful := ⟨fun {x y} f g eq => (sliceHom S x y).injective (by
    rw [sliceHom_apply,sliceHom_apply,eq])⟩
  let := Functor.Full.of_iso u.symm
  let := Functor.Faithful.of_iso u.symm
  let := ModuleFunctor.postcompose_full J
  let : (unmopFunctor (RightExactModuleFunctor C L L k)).IsEquivalence :=
    inferInstanceAs (unmopEquiv (RightExactModuleFunctor C L L k)).functor.IsEquivalence
  exact Functor.Full.of_comp_faithful_iso e

end RelativeSequence
end CatLib
