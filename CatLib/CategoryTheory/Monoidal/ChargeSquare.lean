/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:04:01 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport

/-! # Naturality squares for a change of charge

The charge may change from X to Y when passing through a test object.
Squares in the test object compose and carry both tensor equations
to a different representative of the test object.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {m n k m' n' : C} {X Y U V W Z : C}

/-- Naturality of a crossing whose charge changes from X to Y. -/
def ChargeSquare (s : m ⊗ X ≅ Y ⊗ m) (t : n ⊗ X ≅ Y ⊗ n) (f : m ⟶ n) : Prop :=
  f ▷ X ≫ t.hom = s.hom ≫ Y ◁ f

namespace ChargeSquare
variable {s : m ⊗ X ≅ Y ⊗ m} {t : n ⊗ X ≅ Y ⊗ n} {u : k ⊗ X ≅ Y ⊗ k}
    {f : m ⟶ n} {g : n ⟶ k}
@[reassoc] theorem eq (h : ChargeSquare s t f) :
    f ▷ X ≫ t.hom = s.hom ≫ Y ◁ f := h

theorem comp (h : ChargeSquare s t f) (i : ChargeSquare t u g) : ChargeSquare s u (f ≫ g) := by
  rw [ChargeSquare,comp_whiskerRight,whiskerLeft_comp,Category.assoc,i.eq,h.eq_assoc]

theorem symm {e : m ≅ n} (h : ChargeSquare s t e.hom) : ChargeSquare t s e.inv := by
  unfold ChargeSquare
  apply (cancel_epi (e.hom ▷ X)).mp
  rw [← comp_whiskerRight_assoc,Iso.hom_inv_id,id_whiskerRight,Category.id_comp,
    h.eq_assoc,← whiskerLeft_comp,Iso.hom_inv_id,whiskerLeft_id,Category.comp_id]

def transport (s : m ⊗ X ≅ Y ⊗ m) (e : m ≅ n) : n ⊗ X ≅ Y ⊗ n :=
  (whiskerRightIso e X).symm ≪≫ s ≪≫ whiskerLeftIso Y e

theorem square (s : m ⊗ X ≅ Y ⊗ m) (e : m ≅ n) : ChargeSquare s (transport s e) e.hom := by
  simp only [ChargeSquare,transport,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_inv,
    ← comp_whiskerRight_assoc,Iso.hom_inv_id,id_whiskerRight,Category.id_comp]

theorem charge {a : m ⊗ U ≅ V ⊗ m} {b : n ⊗ U ≅ V ⊗ n} [IsIso f]
    (h : ChargeSquare s t f) (i : ChargeSquare a b f) (x : X ⟶ U) (y : Y ⟶ V)
    (e : m ◁ x ≫ a.hom = s.hom ≫ y ▷ m) : n ◁ x ≫ b.hom = t.hom ≫ y ▷ n := by
  apply (cancel_epi (f ▷ X)).mp
  rw [← whisker_exchange_assoc, i.eq,reassoc_of% e,h.eq_assoc,whisker_exchange]

theorem tensor {a : m ⊗ U ≅ V ⊗ m} {b : n ⊗ U ≅ V ⊗ n}
    {r : m ⊗ W ≅ Z ⊗ m} {p : n ⊗ W ≅ Z ⊗ n} [IsIso f]
    (h : ChargeSquare s t f) (i : ChargeSquare a b f) (j : ChargeSquare r p f)
    (x : X ⊗ U ⟶ W) (y : Y ⊗ V ⟶ Z)
    (e : (α_ m X U).hom ≫ m ◁ x ≫ r.hom =
      s.hom ▷ U ≫ (α_ Y m U).hom ≫ Y ◁ a.hom ≫ (α_ Y V m).inv ≫ y ▷ m) :
    (α_ n X U).hom ≫ n ◁ x ≫ p.hom =
      t.hom ▷ U ≫ (α_ Y n U).hom ≫ Y ◁ b.hom ≫ (α_ Y V n).inv ≫ y ▷ n := by
  apply (cancel_epi (f ▷ X ▷ U)).mp
  rw [associator_naturality_left_assoc,← whisker_exchange_assoc,j.eq,reassoc_of% e,
    ← comp_whiskerRight_assoc,h.eq,comp_whiskerRight_assoc,associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc,i.eq,whiskerLeft_comp_assoc,associator_inv_naturality_right_assoc,
    whisker_exchange]

theorem product {a : m' ⊗ Y ≅ U ⊗ m'} {b : n' ⊗ Y ≅ U ⊗ n'}
    {r : (m' ⊗ m) ⊗ X ≅ V ⊗ (m' ⊗ m)} {p : (n' ⊗ n) ⊗ X ≅ V ⊗ (n' ⊗ n)}
    {d : m' ⟶ n'} [IsIso f] [IsIso d]
    (h : ChargeSquare s t f) (i : ChargeSquare a b d) (j : ChargeSquare r p (d ⊗ₘ f))
    (y : U ⟶ V)
    (e : (α_ m' m X).inv ≫ r.hom = m' ◁ s.hom ≫ (α_ m' Y m).inv ≫ a.hom ▷ m ≫
      (α_ U m' m).hom ≫ y ▷ (m' ⊗ m)) :
    (α_ n' n X).inv ≫ p.hom = n' ◁ t.hom ≫ (α_ n' Y n).inv ≫ b.hom ▷ n ≫
      (α_ U n' n).hom ≫ y ▷ (n' ⊗ n) := by
  apply (cancel_epi (d ⊗ₘ (f ▷ X))).mp
  rw [← tensorHom_id f,associator_inv_naturality_assoc,tensorHom_id,j.eq,reassoc_of% e,
    tensorHom_def d (f ⊗ₘ 𝟙 X),tensorHom_id,Category.assoc,
    ← whiskerLeft_comp_assoc,h.eq,whiskerLeft_comp_assoc,← whisker_exchange_assoc d s.hom,
    associator_inv_naturality_right_assoc,associator_inv_naturality_left_assoc,
    whisker_exchange_assoc,← comp_whiskerRight_assoc,i.eq,comp_whiskerRight_assoc,
    associator_naturality_right_assoc,associator_naturality_middle_assoc,← whisker_exchange,
    tensorHom_def d f,whiskerLeft_comp,Category.assoc]

variable (I : C ⥤ D) [I.Monoidal]

/-- The crossing induced on the images. -/
def map (s : m ⊗ X ≅ Y ⊗ m) : I.obj m ⊗ I.obj X ≅ I.obj Y ⊗ I.obj m :=
  μIso I m X ≪≫ I.mapIso s ≪≫ (μIso I Y m).symm

@[reassoc] theorem map_hom (s : m ⊗ X ≅ Y ⊗ m) :
    (map I s).hom = μ I m X ≫ I.map s.hom ≫ δ I Y m := rfl

theorem map_square (h : ChargeSquare s t f) : ChargeSquare (map I s) (map I t) (I.map f) := by
  rw [ChargeSquare,map_hom,map_hom,μ_natural_left_assoc,← I.map_comp_assoc,h.eq,
    I.map_comp,Category.assoc,Category.assoc,Category.assoc,δ_natural_right]

theorem map_charge {a : m ⊗ U ≅ V ⊗ m} (x : X ⟶ U) (y : Y ⟶ V)
    (e : m ◁ x ≫ a.hom = s.hom ≫ y ▷ m) :
    I.obj m ◁ I.map x ≫ (map I a).hom = (map I s).hom ≫ I.map y ▷ I.obj m := by
  rw [map_hom,map_hom,μ_natural_right_assoc,← I.map_comp_assoc,e,
    I.map_comp,Category.assoc,Category.assoc,Category.assoc,δ_natural_left]

theorem map_tensor {a : m ⊗ U ≅ V ⊗ m} {r : m ⊗ W ≅ Z ⊗ m}
    (x : X ⊗ U ⟶ W) (y : Y ⊗ V ⟶ Z)
    (e : (α_ m X U).hom ≫ m ◁ x ≫ r.hom =
      s.hom ▷ U ≫ (α_ Y m U).hom ≫ Y ◁ a.hom ≫ (α_ Y V m).inv ≫ y ▷ m) :
    (α_ (I.obj m) (I.obj X) (I.obj U)).hom ≫ I.obj m ◁ (μ I X U ≫ I.map x) ≫ (map I r).hom =
      (map I s).hom ▷ I.obj U ≫ (α_ (I.obj Y) (I.obj m) (I.obj U)).hom ≫ I.obj Y ◁ (map I a).hom ≫
        (α_ (I.obj Y) (I.obj V) (I.obj m)).inv ≫ (μ I Y V ≫ I.map y) ▷ I.obj m := by
  have h := congrArg (fun f => μ I m X ▷ I.obj U ≫ μ I (m ⊗ X) U ≫ I.map f ≫ δ I Z m) e
  simp only [I.map_comp,map_associator,map_associator_inv,map_whiskerLeft,map_whiskerRight,
    Category.assoc,μ_δ_assoc,μ_δ,Category.comp_id,
    whiskerRight_μ_δ_assoc] at h
  simp only [map_hom,whiskerLeft_comp,comp_whiskerRight,Category.assoc]
  exact h

theorem map_product {a : m' ⊗ Y ≅ U ⊗ m'} {r : (m' ⊗ m) ⊗ X ≅ V ⊗ (m' ⊗ m)}
    (y : U ⟶ V)
    (e : (α_ m' m X).inv ≫ r.hom = m' ◁ s.hom ≫ (α_ m' Y m).inv ≫ a.hom ▷ m ≫
      (α_ U m' m).hom ≫ y ▷ (m' ⊗ m))
    {p : (I.obj m' ⊗ I.obj m) ⊗ I.obj X ≅ I.obj V ⊗ (I.obj m' ⊗ I.obj m)}
    (j : ChargeSquare p (map I r) (μ I m' m)) :
    (α_ (I.obj m') (I.obj m) (I.obj X)).inv ≫ p.hom = I.obj m' ◁ (map I s).hom ≫
      (α_ (I.obj m') (I.obj Y) (I.obj m)).inv ≫ (map I a).hom ▷ I.obj m ≫
      (α_ (I.obj U) (I.obj m') (I.obj m)).hom ≫ I.map y ▷ (I.obj m' ⊗ I.obj m) := by
  apply (cancel_mono (I.obj V ◁ μ I m' m)).mp
  simp only [Category.assoc,← j.eq,← whisker_exchange (I.map y) (μ I m' m)]
  have h := congrArg (fun f => I.obj m' ◁ μ I m X ≫ μ I m' (m ⊗ X) ≫ I.map f ≫ δ I V (m' ⊗ m)) e
  simp only [I.map_comp,map_associator,map_associator_inv,map_whiskerLeft,map_whiskerRight,
    Category.assoc,μ_δ_assoc,μ_δ,Category.comp_id,
    whiskerLeft_μ_δ_assoc] at h
  simp only [map_hom,whiskerLeft_comp,comp_whiskerRight,Category.assoc]
  exact h

end ChargeSquare
end CatLib
