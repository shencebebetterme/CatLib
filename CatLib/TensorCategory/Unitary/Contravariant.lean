/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:05:25 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Analysis.Complex.Basic

/-! # Forms for a conjugate-linear contravariant tensor functor

A form identifies an object with its image under the contravariant
functor. Forms define adjoints, even before their involutivity or
positivity is known. The tensor product of forms makes the tensor
constraints unitary.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

/-- A strong tensor functor reversing arrows and conjugating scalars. -/
structure ContravariantTensor (C : Type*) [Category* C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] where
  /-- The underlying contravariant functor. -/
  F : C ⥤ Cᵒᵖ
  [additive : F.Additive]
  [monoidal : F.Monoidal]
  map_smul {X Y : C} (z : ℂ) (f : X ⟶ Y) : (F.map (z • f)).unop = conj z • (F.map f).unop

namespace ContravariantTensor
attribute [instance] additive monoidal
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  (D : ContravariantTensor C) {X Y Z W : C}

/-- A nondegenerate form on one object. -/
abbrev Form (X : C) := X ≅ (D.F.obj X).unop

/-- The adjoint relative to the specified forms. -/
def adj (p : D.Form X) (q : D.Form Y) (f : X ⟶ Y) : Y ⟶ X :=
  q.hom ≫ (D.F.map f).unop ≫ p.inv

theorem adj_eq (p : D.Form X) (q : D.Form Y) (f : X ⟶ Y) (g : Y ⟶ X) :
    D.adj p q f = g ↔ q.hom ≫ (D.F.map f).unop = g ≫ p.hom := by
  rw [← cancel_mono p.hom,adj,assoc,assoc,Iso.inv_hom_id,comp_id]

@[simp] theorem adj_id (p : D.Form X) : D.adj p p (𝟙 X) = 𝟙 X := by
  rw [adj,D.F.map_id,unop_id,id_comp,Iso.hom_inv_id]

theorem adj_comp (p : D.Form X) (q : D.Form Y) (r : D.Form Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.adj p r (f ≫ g) = D.adj q r g ≫ D.adj p q f := by
  simp only [adj,D.F.map_comp,unop_comp,assoc,Iso.inv_hom_id_assoc]

@[simp] theorem adj_zero (p : D.Form X) (q : D.Form Y) : D.adj p q 0 = 0 := by
  simp [adj]

theorem adj_add (p : D.Form X) (q : D.Form Y) (f g : X ⟶ Y) :
    D.adj p q (f + g) = D.adj p q f + D.adj p q g := by
  simp only [adj,D.F.map_add,unop_add,Preadditive.add_comp,Preadditive.comp_add]

theorem adj_sum (p : D.Form X) (q : D.Form Y) {I : Type*} (f : I → (X ⟶ Y)) (s : Finset I) :
    D.adj p q (∑ i ∈ s, f i) = ∑ i ∈ s, D.adj p q (f i) := by
  simp only [adj,D.F.map_sum,unop_sum,Preadditive.sum_comp,Preadditive.comp_sum]

theorem adj_smul (p : D.Form X) (q : D.Form Y) (z : ℂ) (f : X ⟶ Y) :
    D.adj p q (z • f) = conj z • D.adj p q f := by
  rw [adj,D.map_smul,Linear.smul_comp,Linear.comp_smul,adj]

/-- The unit form is fixed by the unit constraint. -/
def one : D.Form (𝟙_ C) := (εIso D.F).unop.symm

/-- The product form uses the inverse tensor comparison. -/
def tensor (p : D.Form X) (q : D.Form Y) : D.Form (X ⊗ Y) :=
  (p ⊗ᵢ q) ≪≫ (μIso D.F X Y).unop.symm

theorem tensor_hom (p : D.Form X) (q : D.Form Y) :
    (D.tensor p q).hom = (p.hom ⊗ₘ q.hom) ≫ (δ D.F X Y).unop := rfl

theorem adj_tensor (p : D.Form X) (q : D.Form Y) (r : D.Form Z) (s : D.Form W)
    (f : X ⟶ Z) (g : Y ⟶ W) :
    D.adj (D.tensor p q) (D.tensor r s) (f ⊗ₘ g) = D.adj p r f ⊗ₘ D.adj q s g := by
  apply (D.adj_eq _ _ _ _).mpr
  have e := congrArg Quiver.Hom.unop (δ_natural D.F f g)
  rw [unop_comp,unop_comp,unop_tensorHom] at e
  rw [tensor_hom,tensor_hom,assoc,← e,← assoc,tensorHom_comp_tensorHom,
    ← assoc,tensorHom_comp_tensorHom]
  simp only [adj,assoc,Iso.inv_hom_id,comp_id]

/-- Pull the form on the codomain back along an isomorphism. -/
def pull (q : D.Form Y) (i : X ≅ Y) : D.Form X :=
  i ≪≫ q ≪≫ (D.F.mapIso i).unop

theorem adj_pull (q : D.Form Y) (i : X ≅ Y) :
    D.adj (D.pull q i) q i.hom = i.inv := by
  apply (D.adj_eq _ _ _ _).mpr
  change _ = i.inv ≫ i.hom ≫ q.hom ≫ (D.F.map i.hom).unop
  rw [Iso.inv_hom_id_assoc]

theorem adj_inv {p : D.Form X} {q : D.Form Y} {i : X ≅ Y}
    (h : D.adj p q i.hom = i.inv) : D.adj q p i.inv = i.hom := by
  apply (cancel_epi i.inv).mp
  rw [i.inv_hom_id,← h,← D.adj_comp,h,i.inv_hom_id,D.adj_id]

theorem adj_leftUnitor (p : D.Form X) :
    D.adj (D.tensor D.one p) p (λ_ X).hom = (λ_ X).inv := by
  apply (D.adj_eq _ _ _ _).mpr
  change _ = (λ_ X).inv ≫ ((η D.F).unop ⊗ₘ p.hom) ≫ (δ D.F _ _).unop
  rw [map_leftUnitor,unop_comp,unop_comp,unop_hom_leftUnitor,unop_whiskerRight,
    assoc,leftUnitor_inv_naturality_assoc,tensorHom_def',assoc]

theorem adj_rightUnitor (p : D.Form X) :
    D.adj (D.tensor p D.one) p (ρ_ X).hom = (ρ_ X).inv := by
  apply (D.adj_eq _ _ _ _).mpr
  change _ = (ρ_ X).inv ≫ (p.hom ⊗ₘ (η D.F).unop) ≫ (δ D.F _ _).unop
  rw [map_rightUnitor,unop_comp,unop_comp,unop_hom_rightUnitor,unop_whiskerLeft,
    assoc,rightUnitor_inv_naturality_assoc,tensorHom_def,assoc]

theorem adj_associator (p : D.Form X) (q : D.Form Y) (r : D.Form Z) :
    D.adj (D.tensor (D.tensor p q) r) (D.tensor p (D.tensor q r)) (α_ X Y Z).hom =
      (α_ X Y Z).inv := by
  apply (D.adj_eq _ _ _ _).mpr
  have c := congrArg Quiver.Hom.unop (oplax_associativity D.F X Y Z)
  simp only [unop_comp,unop_whiskerLeft,unop_whiskerRight,unop_hom_associator,assoc] at c
  have l : p.hom ⊗ₘ (D.tensor q r).hom =
      (p.hom ⊗ₘ q.hom ⊗ₘ r.hom) ≫ (D.F.obj X).unop ◁ (δ D.F Y Z).unop := by
    rw [tensor_hom,tensorHom_def p.hom,tensorHom_def p.hom,whiskerLeft_comp,assoc]
  have t : (D.tensor p q).hom ⊗ₘ r.hom =
      ((p.hom ⊗ₘ q.hom) ⊗ₘ r.hom) ≫ (δ D.F X Y).unop ▷ (D.F.obj Z).unop := by
    rw [tensor_hom,tensorHom_def' _ r.hom,tensorHom_def' _ r.hom,comp_whiskerRight,assoc]
  rw [D.tensor_hom p,D.tensor_hom (D.tensor p q),l,t,assoc,assoc,← c,associator_inv_naturality_assoc,assoc]

end ContravariantTensor
end CatLib
