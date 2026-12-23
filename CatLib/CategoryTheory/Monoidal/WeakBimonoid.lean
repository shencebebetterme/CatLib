/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:57:47 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.WeakBimonoidEquations
public import CatLib.CategoryTheory.Monoidal.BraidedFrobenius
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Comon_

/-! # Preservation of weak bimonoids by braided separable Frobenius functors -/

@[expose] public section
namespace CatLib.WeakBimonoid
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open Prebimonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

variable [BraidedCategory C] [BraidedCategory D] {A : C}

def Multiplicative (m : A ⊗ A ⟶ A) (d : A ⟶ A ⊗ A) : Prop :=
  m ≫ d = (d ⊗ₘ d) ≫ tensorμ A A A A ≫ (m ⊗ₘ m)

/-- Equations (2.11)–(2.13). The left sides of the two weak laws use
associativity and coassociativity to put the first two wires together. -/
structure IsWeak (A : C) [MonObj A] [ComonObj A] : Prop where
  mul : Multiplicative (A := A) MonObj.mul ComonObj.comul
  counit : WeakCounit (A := A) MonObj.mul (MonObj.mul ≫ ComonObj.counit) ComonObj.comul
  counit_inv : WeakCounit (A := A) MonObj.mul (MonObj.mul ≫ ComonObj.counit)
    (ComonObj.comul ≫ (β_ A A).inv)
  unit : WeakUnit (A := A) ComonObj.comul (MonObj.one ≫ ComonObj.comul) MonObj.mul
  unit_inv : WeakUnit (A := A) ComonObj.comul (MonObj.one ≫ ComonObj.comul)
    ((β_ A A).inv ≫ MonObj.mul)

variable (F : C ⥤ D)

section
variable [F.LaxBraided] [F.OplaxMonoidal] [IsSeparableFrobenius F]

theorem Multiplicative.map {m : A ⊗ A ⟶ A} {d : A ⟶ A ⊗ A} (h : Multiplicative m d) :
    Multiplicative (μ F A A ≫ F.map m) (F.map d ≫ δ F A A) := by
  have e := preservesMiddle_of_laxBraided F A A A A
  change (δ F A A ⊗ₘ δ F A A) ≫ tensorμ _ _ _ _ ≫ (μ F A A ⊗ₘ μ F A A) =
    Prebimonoidal.conjugate F (tensorμ A A A A) at e
  unfold Multiplicative at h ⊢
  rw [← tensorHom_comp_tensorHom,← tensorHom_comp_tensorHom,Category.assoc,Category.assoc,
    ← Category.assoc (tensorμ ..),← Category.assoc (δ F .. ⊗ₘ δ F ..),e,
    conjugate_outer,← h,Prebimonoidal.conjugate,Functor.map_comp,Category.assoc]

omit [F.OplaxMonoidal] [IsSeparableFrobenius F] in
theorem lax_inverse (A : C) :
    μ F A A ≫ F.map (β_ A A).inv = (β_ (F.obj A) (F.obj A)).inv ≫ μ F A A := by
  apply (cancel_mono (F.map (β_ A A).hom)).mp
  rw [Category.assoc,Category.assoc,← F.map_comp,Iso.inv_hom_id,F.map_id,Category.comp_id,
    Functor.LaxBraided.braided,Iso.inv_hom_id_assoc]

theorem IsWeak.map_of_oplax [MonObj A] [ComonObj A] (h : IsWeak A)
    (op : F.map (β_ A A).inv ≫ δ F A A =
      δ F A A ≫ (β_ (F.obj A) (F.obj A)).inv) :
    let := F.monObjObj A
    let := Functor.obj.instComonObj A F
    IsWeak (F.obj A) := by
  let := F.monObjObj A
  let := Functor.obj.instComonObj A F
  refine ⟨h.mul.map F,?_,?_,?_,?_⟩
  · simpa only [Functor.map_comp,Category.assoc,Functor.obj.μ_def,Functor.obj.ε_def,Functor.obj.Δ_def]
      using h.counit.map F
  · simpa only [Functor.map_comp,Category.assoc,Functor.obj.μ_def,Functor.obj.Δ_def,Functor.obj.ε_def,op]
      using h.counit_inv.map F
  · simpa only [Functor.map_comp,Category.assoc,Functor.obj.η_def,Functor.obj.Δ_def,Functor.obj.μ_def]
      using h.unit.map F
  · have e := h.unit_inv.map F
    rw [F.map_comp _ (MonObj.mul (X := A)),← Category.assoc (μ F ..) (F.map (β_ A A).inv),
      lax_inverse] at e
    simpa only [Functor.map_comp,Category.assoc,Functor.obj.η_def,Functor.obj.Δ_def,Functor.obj.μ_def]
      using e

end

variable [F.LaxMonoidal] [F.OplaxMonoidal] [IsSeparableFrobenius F]

/-- Braidedness as defined in §2 of McCurdy–Street. -/
def ConjugatesBraiding : Prop :=
  ∀ X Y : C, Prebimonoidal.conjugate F (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom

@[instance_reducible]
def ConjugatesBraiding.lax (b : ConjugatesBraiding F) : F.LaxBraided where
  braided X Y := by
    rw [← b,Prebimonoidal.conjugate,Category.assoc,Category.assoc,
      IsSeparableFrobenius.separable,Category.comp_id]

theorem ConjugatesBraiding.oplax (b : ConjugatesBraiding F) (A : C) :
    F.map (β_ A A).inv ≫ δ F A A = δ F A A ≫ (β_ (F.obj A) (F.obj A)).inv := by
  apply (cancel_mono (β_ (F.obj A) (F.obj A)).hom).mp
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,← b,
    Prebimonoidal.conjugate,IsSeparableFrobenius.separable_assoc,
    ← F.map_comp_assoc,Iso.inv_hom_id,F.map_id,Category.id_comp]

/-- McCurdy–Street, Corollary 3.4. -/
theorem IsWeak.map [MonObj A] [ComonObj A] (h : IsWeak A) (b : ConjugatesBraiding F) :
    let := F.monObjObj A
    let := Functor.obj.instComonObj A F
    IsWeak (F.obj A) := by
  let := b.lax F
  exact h.map_of_oplax F (b.oplax F A)

end CatLib.WeakBimonoid
