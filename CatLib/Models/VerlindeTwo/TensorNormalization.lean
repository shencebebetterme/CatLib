/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:32:18 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TensorComparison

/-! # Normalization of the natural comparison on every tensor channel -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
local notation "Q" => Quotient hq
local notation "T" => curriedTensor (Quotient hq)
local notation "H" => quotientTensor hq
local notation "P" => project hq

theorem tensorComparisonAt_weights (a b : Weight) :
    tensorComparisonAt hq (V hq a) (V hq b) = onWeights hq a b := by
  obtain ⟨i,rfl⟩ := (simpleEquiv hq).symm.surjective a
  obtain ⟨j,rfl⟩ := (simpleEquiv hq).symm.surjective b
  let a := (simpleEquiv hq).symm i
  let b := (simpleEquiv hq).symm j
  let f := eqToIso (congrArg SimpleClass.rep ((simpleEquiv hq).apply_symm_apply i).symm) ≪≫
    repIso hq a
  let g := eqToIso (congrArg SimpleClass.rep ((simpleEquiv hq).apply_symm_apply j).symm) ≪≫
    repIso hq b
  let u := (tensorComparison hq).hom
  have e := NatTrans.congr_app (u.naturality f.hom) j.rep
  simp only [NatTrans.comp_app] at e
  have h := (u.app (V hq a)).naturality g.hom
  have w : (u.app i.rep).app j.rep = (onSimples hq i j).hom :=
    Semisimple.bilinearIso_hom_app k (split hq) (semisimple hq) (split hq)
      (semisimple hq) (T) (H) (onSimples hq) i j
  apply Iso.ext
  apply (cancel_epi (f.hom ⊗ₘ g.hom)).mp
  rw [MonoidalCategory.tensorHom_def, Category.assoc]
  change ((T).map f.hom).app j.rep ≫ ((T).obj (V hq a)).map g.hom ≫
    (u.app (V hq a)).app (V hq b) = _
  rw [h, ← Category.assoc, e, w, Category.assoc]
  change ((f.hom ⊗ₘ g.hom) ≫ (onWeights hq a b).hom ≫
    ((H).obj (V hq a)).map g.inv ≫ ((H).map f.inv).app j.rep) ≫
    ((H).map f.hom).app j.rep ≫ ((H).obj (V hq a)).map g.hom = _
  have r : ((H).map f.inv).app j.rep ≫ ((H).map f.hom).app j.rep = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← (H).map_comp, f.inv_hom_id, (H).map_id, NatTrans.id_app]
  simp only [Category.assoc, ← Category.assoc ((H).map f.inv |>.app j.rep), r,
    Category.id_comp, ← ((H).obj (V hq a)).map_comp, g.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id, MonoidalCategory.tensorHom_def]
  rfl

theorem tensorModules_weights (a b : Weight) :
    tensorModules hq (alcove hq a) (alcove hq b) ≪≫ (P).mapIso (tensorPairIso hq a b) =
      tensorPair hq a b := by
  change tensorComparisonAt hq (V hq a) (V hq b) ≪≫ _ = _
  rw [tensorComparisonAt_weights, onWeights]
  ext
  simp

end CatLib.VerlindeTwo.Summand
