/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:33:57 +08:00
-/
module

public import CatLib.FusionCategory.LocalRestriction
public import CatLib.FusionCategory.DescentInStages

/-! # Tensor compatibility of the relative forgetful comparison

Restriction of scalars is lax monoidal for the quotient tensor products.
Under this structure, forgetting the second module action commutes
monoidally with condensing the first algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {A B : C} [MonObj A] [MonObj B] [IsCommMonObj A] [IsCommMonObj B]
    (ha : IsConnectedEtaleAlgebraObject k A) (u : A ⟶ B) [IsMonHom u]

attribute [local instance] restrictScalarsLaxMonoidal
local notation "L" => fromExtension u
local notation "R" => flattenExtension ha u

/-- Restricting the flattened module agrees monoidally with forgetting
the outer module structure. -/
theorem flattenRestriction_monoidal :
    let := braidedFusion k A ha
    let := (braidedFusion k A ha).rigid
    (flattenRestriction ha u).hom.IsMonoidal := by
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  let F := (R).equiv.functor
  let U := forget A
  let j := (flattenRestriction ha u).hom
  have hj (X) : U.map (j.app X) = 𝟙 ((forget A).obj ((forget (L).X).obj X)) := rfl
  constructor
  · apply U.map_injective
    change U.map ((ε (restrictScalars u) ≫ (restrictScalars u).map (ε F)) ≫ j.app _) =
      U.map (ε (forget (L).X))
    erw [U.map_comp, hj, Category.comp_id, U.map_comp, restrictScalars_unit, forget_ε]
    change u ≫ (forget B).map (ε (R).equiv.functor) = u
    rw [flattenExtension_unit, Category.comp_id]
  · intro X Y
    let := flattenExtensionForget_monoidal ha u
    have cmp := NatTrans.IsMonoidal.tensor (τ := (flattenExtensionForget ha u).hom) X Y
    change μ (F ⋙ forget B) X Y ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (forget (L).X ⋙ U) X Y at cmp
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp] at cmp
    let S := F ⋙ restrictScalars u
    have : Epi (μ U (S.obj X) (S.obj Y)) := by
      rw [forget_tensorator]
      infer_instance
    apply U.map_injective
    apply (cancel_epi (μ U (S.obj X) (S.obj Y))).mp
    change _ ≫ U.map (μ S X Y ≫ j.app (X ⊗ Y)) =
      _ ≫ U.map ((j.app X ⊗ₘ j.app Y) ≫ μ (forget (L).X) X Y)
    erw [U.map_comp, U.map_comp, ← μ_natural_assoc U (j.app X) (j.app Y), hj, hj, hj,
      Category.comp_id, id_tensorHom_id, Category.id_comp]
    change μ U (S.obj X) (S.obj Y) ≫ U.map (μ (restrictScalars u) (F.obj X) (F.obj Y) ≫
      (restrictScalars u).map (μ F X Y)) = μ (forget (L).X ⋙ U) X Y
    erw [U.map_comp, ← Category.assoc, restrictScalars_tensor u]
    exact cmp

variable {D : Type*} [Category* D] [FusionCategory k D] [BraidedCategory D]
    {Z : D} [MonObj Z] [IsCommMonObj Z]
    (E : LinearBraidedEquivalence k (LocalModules A) D)
    (hb : IsConnectedEtaleAlgebraObject k B)
    (i : E.equiv.functor.mapMon.obj (fromExtension u).toMon ≅ Mon.mk Z)

/-- The natural forgetful comparison of successive condensation
intertwines the relative tensor products and the algebra units. -/
theorem relativeCondensationForget_monoidal :
    (relativeCondensationForget (Z := Z) ha u E hb i).hom.IsMonoidal := by
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  let c := fromExtension_connectedEtale k A u hb
  let := (L).comm
  let T := (R).equiv
  let F := E.equiv.functor
  let M := E.condensationEquivalence (A := (L).X) (B := Z) c.1.2 i
  let s := condensationForget (Z := Z) E c.1.2 i
  let : s.hom.IsMonoidal := condensationForget_monoidal E c.1.2 i
  let : (flattenRestriction ha u).hom.IsMonoidal := flattenRestriction_monoidal ha u
  let := T.inverseMonoidal
  let b : T.functor ⋙ restrictScalars u ⋙ F ≅ M.equiv.functor ⋙ forget Z :=
    (Functor.associator T.functor (restrictScalars u) F).symm ≪≫
      Functor.isoWhiskerRight (flattenRestriction ha u) F ≪≫ s
  let : b.hom.IsMonoidal := by
    simp only [b, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  let e := MonoidalQuotient.compareThrough T b
  have eq : (relativeCondensationForget (Z := Z) ha u E hb i).hom = e.inv := by
    ext X
    simp only [relativeCondensationForget, e, MonoidalQuotient.compareThrough, b, s,
      condensationForget, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_inv,
      Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv,
      Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      NatTrans.comp_app, NatTrans.id_app, Functor.associator_hom_app,
      Equivalence.invFunIdAssoc_hom_app, Functor.comp_map, Functor.map_comp]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
  let : e.hom.IsMonoidal := MonoidalQuotient.compareThrough_monoidal T b
  rw [eq]
  infer_instance

end CatLib.LocalModules
