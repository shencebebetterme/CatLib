/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:25:16 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Basic
public import CatLib.TensorCategory.Equivariantization.Coherence

/-! # Transporting the trivial degree of a categorical action

For `g = 1`, write `ι_g : X ≅ T g X` for the inverse unitor, reindexed
along this equality. We record the multiplication and conjugation identities
needed for a crossing supported entirely in the neutral component.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]

/-- The product comparison `T 1 (T g X) ≅ T (1*g) X` followed by reindexing
is the action unitor at `T g X`. -/
theorem oneIso_act (g : G) (X : C) :
    (oneIso G C).hom.app ((act C g).obj X) = (mulIso C 1 g).hom.app X ≫
      eqToHom (congrArg (fun t => (act C t).obj X) (one_mul g)) := by
  have reindex {i j : G} (e : i = j) (f : Discrete.mk i ⟶ Discrete.mk j) :
      f ⊵ₗ X = eqToHom (congrArg (fun t => (act C t).obj X) e) := by
    subst j
    rw [Subsingleton.elim f (𝟙 _), id_actionHomLeft]
    rfl
  apply (cancel_epi ((mulIso C 1 g).inv.app X)).mp
  rw [Iso.inv_hom_id_app_assoc, ← reindex (one_mul g) (λ_ (Discrete.mk g)).hom]
  exact (leftUnitor_actionHom (Discrete.mk g) X).symm

/-- The canonical identification `X ≅ T g X` for any expression `g` equal to `1`. -/
def insertOne {g : G} (e : g = 1) (X : C) : X ≅ (act C g).obj X := by
  subst g
  exact (oneIso G C).symm.app X

@[reassoc] theorem insertOne_hom {g : G} (e : g = 1) (X : C) :
    (insertOne e X).hom ≫ eqToHom (congrArg (fun t => (act C t).obj X) e) =
      (oneIso G C).inv.app X := by
  subst g
  rw [eqToHom_refl, Category.comp_id]
  rfl

/-- Inserting `1*1` equals inserting `1` twice. -/
@[reassoc] theorem insertOne_mul (G : Type*) [Group G] [CategoricalGroupAction G C] (X : C) :
    (insertOne (one_mul (1 : G)) X).hom ≫ (mulIso C 1 1).inv.app X =
      (oneIso G C).inv.app X ≫ (oneIso G C).inv.app ((act C (1 : G)).obj X) := by
  apply (cancel_mono ((oneIso G C).hom.app ((act C (1 : G)).obj X))).mp
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id, oneIso_act,
    Iso.inv_hom_id_app_assoc, insertOne_hom]

/-- Conjugating a trivial degree transports its canonical insertion. -/
@[reassoc] theorem insertOne_conjugate (h : G) (X : C) :
    (act C h).map ((oneIso G C).inv.app X) ≫ (conjugationIso C h 1).hom.app X =
      (insertOne (show h * 1 * h⁻¹ = 1 by simp) ((act C h).obj X)).hom := by
  have aux {a : G} (e : a = 1) (p : h * 1 = a * h) :
      (act C h).map ((oneIso G C).inv.app X) ≫ (mulIso C h 1).hom.app X ≫
        (eqToIso (congrArg (act C) p)).hom.app X ≫ (mulIso C a h).inv.app X =
        (insertOne e ((act C h).obj X)).hom := by
    subst a
    change _ = (oneIso G C).inv.app ((act C h).obj X)
    apply (cancel_mono ((oneIso G C).hom.app ((act C h).obj X))).mp
    simp only [Category.assoc, Iso.inv_hom_id_app]
    rw [oneIso_act, Iso.inv_hom_id_app_assoc, eqToIso.hom, eqToHom_app, eqToHom_trans]
    rw [← map_oneIso, ← Functor.map_comp, Iso.inv_hom_id_app]
    exact (act C h).map_id _
  exact aux (show h * 1 * h⁻¹ = 1 by simp) (by simp)

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable (G : Type*) [Group G] [MonoidalCategory C] [CategoricalGroupAction G C]
  [MonoidalGroupAction G C]

/-- Inserting the identity action respects the tensor product. -/
theorem oneIso_inv_tensor (X Y : C) :
    (oneIso G C).inv.app (X ⊗ Y) ≫ δ (act C (1 : G)) X Y =
      ((oneIso G C).inv.app X ⊗ₘ (oneIso G C).inv.app Y) := by
  apply (cancel_mono (μ (act C (1 : G)) X Y)).mp
  rw [Category.assoc, δ_μ, Category.comp_id, ← NatTrans.IsMonoidal.tensor, id_μ, Category.id_comp]

/-- Inserting the identity action and applying its counit gives `𝟙 (𝟙_ C)`. -/
theorem oneIso_inv_unit :
    (oneIso G C).inv.app (𝟙_ C) ≫ η (act C (1 : G)) = 𝟙 _ := by
  have h := NatTrans.IsMonoidal.unit (τ := (oneIso G C).inv)
  rw [id_ε, Category.id_comp] at h
  rw [h, ε_η]
  rfl

end CatLib.CategoricalGroupAction
