/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:52:45 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildDinaturality
public import Mathlib.CategoryTheory.Products.Basic

/-! # Natural transformations of the iterated tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild.Words
open CategoryTheory MonoidalCategory Opposite
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u v
local notation "Word" => DavydovYetter.Multilinear.Word

/-- The product category of n ordered variables. The empty tuple has a unique arrow. -/
@[instance_reducible] def tupleCategory (C : Type u) [Category.{v} C] :
    (n : ℕ) → Category.{v} (Word C n)
  | 0 => { Hom := fun _ _ => PUnit.{v+1}, id := fun _ => PUnit.unit, comp := fun _ _ => PUnit.unit }
  | n+1 => letI := tupleCategory C n; inferInstanceAs (Category.{v} (C × Word C n))

attribute [local instance] tupleCategory

/-- The actual n-variable tensor functor, right-associated with the unit as the empty tensor. -/
def tensorFunctor (C : Type*) [Category* C] [MonoidalCategory C] : (n : ℕ) → Word C n ⥤ C
  | 0 => (Functor.const _).obj (𝟙_ C)
  | n+1 => (𝟭 C).prod (tensorFunctor C n) ⋙ tensor C

/-- Reindex tuples along a contravariant equivalence, at every arity. -/
def relabel {D C : Type*} [Category.{v} D] [Category.{v} C] (e : Dᵒᵖ ≌ C) :
    (n : ℕ) → (Word D n)ᵒᵖ ≌ Word C n
  | 0 => {
      functor := { obj := fun _ => PUnit.unit, map := fun _ => PUnit.unit }
      inverse := { obj := fun _ => op PUnit.unit, map := fun _ => Quiver.Hom.op (show (_ : Word D 0) ⟶ _ from PUnit.unit) }
      unitIso := NatIso.ofComponents (fun _ => { hom := Quiver.Hom.op (show (_ : Word D 0) ⟶ _ from PUnit.unit), inv := Quiver.Hom.op (show (_ : Word D 0) ⟶ _ from PUnit.unit) })
      counitIso := NatIso.ofComponents (fun _ => { hom := PUnit.unit, inv := PUnit.unit }) }
  | n+1 => (prodOpEquiv D (D := Word D n)).trans (e.prod (relabel e n))

/-- An elementary step is a genuine morphism of the tuple category. -/
def Step.toHom {D : Type*} [Category.{v} D] {n : ℕ} {x y : Word D n} (q : Step D x y) : x ⟶ y := by
  induction q with
  | @head n X Y g s => exact g ×ₘ 𝟙 s
  | tail X q ih => exact 𝟙 X ×ₘ ih

/-- It suffices to check naturality of a transformation on arrows changing one input. -/
theorem natural_of_steps {D B : Type*} [Category.{v} D] [Category* B] (n : ℕ)
    (F G : (Word D n)ᵒᵖ ⥤ B) (a : ∀ X, F.obj X ⟶ G.obj X)
    (h : ∀ {x y : Word D n} (q : Step D x y), F.map q.toHom.op ≫ a (op x) = a (op y) ≫ G.map q.toHom.op)
    {X Y : (Word D n)ᵒᵖ} (f : X ⟶ Y) : F.map f ≫ a Y = a X ≫ G.map f := by
  induction n generalizing B with
  | zero =>
    obtain ⟨⟨⟩⟩ := X
    obtain ⟨⟨⟩⟩ := Y
    have e : f = 𝟙 _ := by apply Quiver.Hom.unop_inj; exact @Subsingleton.elim PUnit _ _ _
    rw [e,F.map_id,G.map_id,Category.id_comp,Category.comp_id]
  | succ n ih =>
    let K := (Prod.sectR X.unop.1 (Word D n)).op
    have ht := ih (K ⋙ F) (K ⋙ G) (fun z => a (K.obj z)) (fun z => h (.tail X.unop.1 z)) f.unop.2.op
    have hh := h (.head f.unop.1 Y.unop.2)
    have e : f = K.map f.unop.2.op ≫ (Step.head f.unop.1 Y.unop.2).toHom.op := by
      apply Quiver.Hom.unop_inj
      change f.unop = (f.unop.1 ×ₘ 𝟙 Y.unop.2) ≫ (𝟙 X.unop.1 ×ₘ f.unop.2)
      ext <;> simp
    rw [e,F.map_comp,G.map_comp,Category.assoc,hh,← Category.assoc]
    exact (ht =≫ _).trans (Category.assoc _ _ _)

end CatLib.InternalHochschild.Words
