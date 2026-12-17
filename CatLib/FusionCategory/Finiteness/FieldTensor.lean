/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:50:41 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.FramedCategory
public import CatLib.FusionCategory.Finiteness.NumberFieldMultifusion

/-! # Tensor products of frames over an intermediate field -/

@[expose] public section
noncomputable section
namespace CatLib.AlgebraicTensorCoordinates
open CategoryTheory MonoidalCategory MonoidalPreadditive Semisimple AlgebraicFrame
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [CharZero k] {C : Type*} [Category* C] [MultifusionCategory k C]
    {K : IntermediateField ℚ k} {P : AlgebraicTensorCoordinates k C} (h : P.DefinedOver K)

namespace DefinedOver
include h

private theorem simple_tensor {i j i' j' : SimpleClass C} {f : i.rep ⟶ i'.rep}
    {g : j.rep ⟶ j'.rep} (hf : ScalarOver K f) (hg : ScalarOver K g) :
    (P.binary i j).DefinedOver (P.binary i' j') K (f ⊗ₘ g) := by
  rcases hf with rfl | ⟨rfl,a,ha,rfl⟩
  · rw [zero_tensor]
    exact definedOver_zero _ _ _
  rcases hg with rfl | ⟨rfl,b,hb,rfl⟩
  · rw [tensor_zero]
    exact definedOver_zero _ _ _
  simpa [MonoidalCategory.tensorHom_def] using ((h.binary i j).smul ha).smul hb

theorem tensorHom {X Y Z T : C} {A : AlgebraicFrame k X} {B : AlgebraicFrame k Y}
    {A' : AlgebraicFrame k Z} {B' : AlgebraicFrame k T} {f : X ⟶ Z} {g : Y ⟶ T}
    (hf : A.DefinedOver A' K f) (hg : B.DefinedOver B' K g) :
    (A.tensor P.binary B).DefinedOver (A'.tensor P.binary B') K (f ⊗ₘ g) := by
  rintro ⟨i,j,t⟩ ⟨p,q,s⟩
  change ScalarOver K (_ ≫ _ ≫ _)
  dsimp only [AlgebraicFrame.tensor]
  rw [Category.assoc, ← Category.assoc (f ⊗ₘ g), tensorHom_comp_tensorHom,
    ← Category.assoc (A.ι i ⊗ₘ B.ι j), tensorHom_comp_tensorHom]
  exact (h.simple_tensor (hf.entry i p) (hg.entry j q)).entry t s

/-- The tensor product of the descended objects. -/
def tensor (A B : Framed K C) : Framed K C where
  obj := A.obj ⊗ B.obj
  frame := A.frame.tensor P.binary B.frame
  rational := by simpa using h.tensorHom A.rational B.rational

/-- The descended unit. -/
def tensorUnit : Framed K C := ⟨_,P.unit,h.unit⟩

/-- The associator on arbitrary frames is already defined over the same
field as its components on simple triples. -/
theorem assoc_hom (A B E : Framed K C) :
    (h.tensor (h.tensor A B) E).frame.DefinedOver (h.tensor A (h.tensor B E)).frame K
      (α_ A.obj B.obj E.obj).hom := by
  have eq :
      ∑ i, ∑ j, ∑ l, ((A.frame.π i ⊗ₘ B.frame.π j) ⊗ₘ E.frame.π l) ≫
        (α_ (A.frame.label i).rep (B.frame.label j).rep (E.frame.label l).rep).hom ≫
        (A.frame.ι i ⊗ₘ (B.frame.ι j ⊗ₘ E.frame.ι l)) = (α_ A.obj B.obj E.obj).hom := by
    simp_rw [← Category.assoc, associator_naturality, Category.assoc, tensorHom_comp_tensorHom]
    simp only [← Preadditive.comp_sum, ← tensor_sum, ← sum_tensor, total, id_tensorHom_id,
      Category.comp_id]
  rw [← eq]
  refine definedOver_sum fun i => definedOver_sum fun j => definedOver_sum fun l => ?_
  exact (h.tensorHom (h.tensorHom (A.rational.projection i) (B.rational.projection j))
    (E.rational.projection l)).comp ((h.assoc _ _ _).1.comp
      (h.tensorHom (A.rational.inclusion i) (h.tensorHom (B.rational.inclusion j)
        (E.rational.inclusion l))))

theorem assoc_inv (A B E : Framed K C) :
    (h.tensor A (h.tensor B E)).frame.DefinedOver (h.tensor (h.tensor A B) E).frame K
      (α_ A.obj B.obj E.obj).inv := by
  have eq :
      ∑ i, ∑ j, ∑ l, (A.frame.π i ⊗ₘ (B.frame.π j ⊗ₘ E.frame.π l)) ≫
        (α_ (A.frame.label i).rep (B.frame.label j).rep (E.frame.label l).rep).inv ≫
        ((A.frame.ι i ⊗ₘ B.frame.ι j) ⊗ₘ E.frame.ι l) = (α_ A.obj B.obj E.obj).inv := by
    simp_rw [← Category.assoc, associator_inv_naturality, Category.assoc, tensorHom_comp_tensorHom]
    simp only [← Preadditive.comp_sum, ← tensor_sum, ← sum_tensor, total, id_tensorHom_id,
      Category.comp_id]
  rw [← eq]
  refine definedOver_sum fun i => definedOver_sum fun j => definedOver_sum fun l => ?_
  exact (h.tensorHom (A.rational.projection i) (h.tensorHom (B.rational.projection j)
    (E.rational.projection l))).comp ((h.assoc _ _ _).2.comp
      (h.tensorHom (h.tensorHom (A.rational.inclusion i) (B.rational.inclusion j))
        (E.rational.inclusion l)))

end DefinedOver
end CatLib.AlgebraicTensorCoordinates
