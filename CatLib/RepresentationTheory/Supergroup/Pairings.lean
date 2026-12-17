/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:22:06 +08:00
-/
module

public import CatLib.RepresentationTheory.Supergroup.DualAction
public import CatLib.RepresentationTheory.Supergroup.RepCompletion
public import CatLib.RepresentationTheory.OrientedBrauer.SignedForm

/-! # Nondegenerate pairings in the representation category -/

@[expose] public section
noncomputable section
namespace CatLib.Supergroup.Rep
open CategoryTheory MonoidalCategory Limits OrientedBrauer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    {G : CommMon C ⥤ GrpCat.{v}}
    (P : Rep G) (Y : C) [ExactPairing P.V Y]

/-- Both maps of a dual pairing are equivariant for the contragredient action. -/
@[instance_reducible] def pairing : ExactPairing P (P.contragredient Y) where
  coevaluation' := ⟨η_ P.V Y, fun A g => (Category.id_comp _).trans (P.dualAct_cup Y A g).symm⟩
  evaluation' := ⟨ε_ P.V Y, fun A g => (P.dualAct_cap Y A g).trans (Category.comp_id _).symm⟩
  coevaluation_evaluation' := by
    apply Hom.ext
    change (𝟙 Y ⊗ₘ η_ P.V Y) ≫ (α_ Y P.V Y).inv ≫ (ε_ P.V Y ⊗ₘ 𝟙 Y) =
      (ρ_ Y).hom ≫ (λ_ Y).inv
    rw [id_tensorHom, tensorHom_id, ExactPairing.coevaluation_evaluation]
  evaluation_coevaluation' := by
    apply Hom.ext
    change (η_ P.V Y ⊗ₘ 𝟙 P.V) ≫ (α_ P.V Y P.V).hom ≫ (𝟙 P.V ⊗ₘ ε_ P.V Y) =
      (λ_ P.V).hom ≫ (ρ_ P.V).inv
    rw [tensorHom_id, id_tensorHom, ExactPairing.evaluation_coevaluation]

/-- Invariance of a form makes the associated self-duality equivariant. -/
def selfDual (e : P.V ≅ Y)
    (h : ∀ (A : CommMon C) (g : G.obj A), product (P.act A g) (P.act A g) ≫
      (free A).map ((e.hom ⊗ₘ 𝟙 _) ≫ ε_ P.V Y) = (free A).map ((e.hom ⊗ₘ 𝟙 _) ≫ ε_ P.V Y)) :
    P ≅ P.contragredient Y :=
  isoMk e fun A g => by
    apply P.eq_of_evaluation Y A g
    have eq := h A g
    rw [CategoryTheory.Functor.map_comp, ← product_map, CategoryTheory.Functor.map_id,
      ← Category.assoc, product_comp, Category.comp_id] at eq
    refine eq.trans ?_
    conv_lhs => rhs; rw [← P.dualAct_cap Y A g]
    rw [← Category.assoc, product_comp, Category.id_comp]
    rfl

variable {k : Type*} [CommRing k] [Preadditive C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C] {t s : k}

/-- A free-module action preserves the dimension of the underlying object. -/
theorem hasDimension (h : HasDimension t P.V) : HasDimension t P := by
  obtain ⟨Z,_,r⟩ := h
  exact ⟨P.contragredient Z,P.pairing Z,Hom.ext r⟩

/-- A symmetric or skew form invariant over every coefficient algebra
defines a nondegenerate form in representations. -/
def signed (e : P.V ≅ Y) (dim : crossingClosure P.V Y = t • 𝟙 (𝟙_ C))
    (symm : (β_ P.V P.V).hom ≫ (e.hom ⊗ₘ 𝟙 _) ≫ ε_ P.V Y =
      s • ((e.hom ⊗ₘ 𝟙 _) ≫ ε_ P.V Y))
    (h : ∀ (A : CommMon C) (g : G.obj A), product (P.act A g) (P.act A g) ≫
      (free A).map ((e.hom ⊗ₘ 𝟙 _) ≫ ε_ P.V Y) = (free A).map ((e.hom ⊗ₘ 𝟙 _) ≫ ε_ P.V Y)) :
    SignedForm t s (Rep G) where
  X := P
  Y := P.contragredient Y
  pair := P.pairing Y
  self := P.selfDual Y e h
  dimension := Hom.ext dim
  symmetry := Hom.ext symm

end CatLib.Supergroup.Rep
