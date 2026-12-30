/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:42:21 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneSemisimple
public import CatLib.CategoryTheory.Semisimple.AdditiveExtension
public import CatLib.CategoryTheory.Abelian.DeligneProduct.LinearLift
public import CatLib.TwoCategory.RTDefect.MonoidalExtension

/-! # The abelian universal property of a semisimple Deligne product

Retain the specified exterior functor, including when it carries a chosen
monoidal structure. The object universes of the factors, the product and the
linear abelian test category may all differ.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple
open CatLib.TwoCategory.RTDefect

namespace CatLib
universe v z
variable {k : Type*} [Field k]
  {C D P : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} P]

namespace TensorCategory.IsDeligneProduct

variable [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P]
    {J : C × D ⥤ P} (h : IsDeligneProduct k J)
attribute [local instance] Abelian.hasFiniteBiproducts

include h in
/-- The decomposition of an object of the product into pure tensors. -/
theorem decomposition (Z : P) : Nonempty (Decomposition J.obj Z) := by
  obtain ⟨n, a, b, ⟨hb⟩, ⟨e⟩⟩ := h.generates.exists_biproduct Z
  refine ⟨⟨n, a, fun i => b.ι i ≫ e.hom, fun i => e.inv ≫ b.π i, ?_, ?_, ?_⟩⟩
  · intro i
    simp
  · intro i j hij
    simp [hij]
  · simpa [Preadditive.comp_sum, Preadditive.sum_comp] using
      congrArg (fun f => e.inv ≫ f ≫ e.hom) (IsBilimit.total hb)

variable [∀ X : C, Projective X] [∀ Y : D, Projective Y]

include h in
/-- The exterior functor is right exact and linear in each variable. -/
theorem rightExactBilinear : CatLib.rightExactBilinear k C D P J := by
  have := h.isBilinear.additive_left
  have := h.isBilinear.additive_right
  exact ⟨fun Y => ⟨(exact_of_all_projective (Prod.sectL C Y ⋙ J)).2,
      h.isBilinear.linear_left Y⟩,
    fun X => ⟨(exact_of_all_projective (Prod.sectR X D ⋙ J)).2,
      h.isBilinear.linear_right X⟩⟩

/-- In semisimple abelian categories the Hom formula and generation by finite
sums give the Deligne universal property with exactly the original functor. -/
def universal [∀ Z : P, Projective Z] : DeligneTensorProduct.{v,z} k C D P where
  tensor := ⟨J, h.rightExactBilinear⟩
  universal A _ _ _ := by
    let R := deligneRestriction k A ⟨J, h.rightExactBilinear⟩
    have bij (F G : RightExactLinearFunctor k P A) :
        Function.Bijective (R.map : (F ⟶ G) → (R.obj F ⟶ R.obj G)) := by
      let : F.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
      let : G.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ G.property.1
      constructor
      · intro f g eq
        exact ObjectProperty.hom_ext _ (natTrans_ext_of_additive h.decomposition
          fun i => congrArg (fun a : R.obj F ⟶ R.obj G => a.hom.app i) eq)
      · intro a
        let t : J ⋙ F.obj ⟶ J ⋙ G.obj := a.hom
        have nat {i j} (u : J.obj i ⟶ J.obj j) :
            F.obj.map u ≫ t.app j = t.app i ≫ G.obj.map u := by
          induction u using pair_hom_induction h with
          | map f => exact t.naturality f
          | add f g hf hg => simp only [Functor.comp_obj, Functor.map_add, Preadditive.add_comp,
              Preadditive.comp_add, hf, hg]
        obtain ⟨b, hb⟩ := exists_natTrans_of_additive h.decomposition F.obj G.obj t.app nat
        exact ⟨ObjectProperty.homMk b, ObjectProperty.hom_ext _ (NatTrans.ext (funext hb))⟩
    refine { faithful := ⟨fun h => (bij _ _).1 h⟩, full := ⟨(bij _ _).2⟩, essSurj := ⟨fun H => ?_⟩ }
    let (Y : D) : (Prod.sectL C Y ⋙ H.obj).Additive :=
      rightExactFunctor_le_additiveFunctor _ _ _ (H.property.1 Y).1
    let (Y : D) : (Prod.sectL C Y ⋙ H.obj).Linear k := (H.property.1 Y).2
    let (X : C) : (Prod.sectR X D ⋙ H.obj).Additive :=
      rightExactFunctor_le_additiveFunctor _ _ _ (H.property.2 X).1
    let (X : C) : (Prod.sectR X D ⋙ H.obj).Linear k := (H.property.2 X).2
    obtain ⟨F, _, _, ⟨e⟩⟩ := h.generates.exists_linear_extension
      ((LinearTensorProduct.IsBilinear.of_separate (k := k) H.obj).isLinearOver h)
    exact ⟨⟨F, (exact_of_all_projective F).2, inferInstanceAs (F.Linear k)⟩,
      ⟨ObjectProperty.isoMk _ e⟩⟩

end TensorCategory.IsDeligneProduct
end CatLib
