/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:03:36 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.FieldMonoidal
public import CatLib.FusionCategory.Finiteness.NumberFieldTensorFunctor

/-! # The tensor functor over the common field of definition -/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.TensorFunctorDefinedOver
open CategoryTheory MonoidalCategory MonoidalPreadditive Semisimple AlgebraicFrame
open Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type*} [Field k] [CharZero k] {C D : Type*} [Category* C] [Category* D]
    [MultifusionCategory k C] [MultifusionCategory k D] {K : IntermediateField ℚ k}
    {P : AlgebraicTensorCoordinates k C} {Q : AlgebraicTensorCoordinates k D}
    {F : C ⥤ D} [F.Additive] [F.Linear k] {H : ImageFrames k F}
    [n : F.Monoidal] (h : TensorFunctorDefinedOver P Q F H n K)

include h

private theorem map_simple {i j : SimpleClass C} {f : i.rep ⟶ j.rep}
    (hf : ScalarOver K f) : (H i).DefinedOver (H j) K (F.map f) := by
  rcases hf with rfl | ⟨rfl,a,ha,rfl⟩
  · rw [F.map_zero]
    exact definedOver_zero _ _ _
  simpa using (h.1 i).smul ha

/-- The functor sends every matrix over the field to a matrix over the field. -/
theorem map_hom {X Y : C} {A : AlgebraicFrame k X} {B : AlgebraicFrame k Y}
    {f : X ⟶ Y} (hf : A.DefinedOver B K f) :
    (A.map F H).DefinedOver (B.map F H) K (F.map f) := by
  rintro ⟨i,t⟩ ⟨j,s⟩
  change ScalarOver K (_ ≫ _ ≫ _)
  dsimp only [AlgebraicFrame.map]
  rw [Category.assoc, ← Category.assoc (F.map f), ← F.map_comp,
    ← Category.assoc (F.map _), ← F.map_comp]
  exact (h.map_simple (hf.entry i j)).entry t s

/-- The descended functor retains the original underlying objects and maps. -/
def functor : Framed K C ⥤ Framed K D where
  obj A := ⟨_, A.frame.map F H, by simpa using h.map_hom A.rational⟩
  map f := ⟨_, h.map_hom f.property⟩
  map_id X := Subtype.ext (F.map_id X.obj)
  map_comp f g := Subtype.ext (F.map_comp f.val g.val)

instance additive : h.functor.Additive where
  map_add := by intros; exact Subtype.ext (F.map_add)

instance linear : h.functor.Linear K where
  map_smul f r := Subtype.ext (F.map_smul (r : k) f.val)

variable (p : P.DefinedOver K) (q : Q.DefinedOver K)

/-- Simple-pair comparisons extend to every pair of frames. -/
theorem comparison (A B : Framed K C) :
    (q.tensor (h.functor.obj A) (h.functor.obj B)).frame.IsoOver
      (h.functor.obj (p.tensor A B)).frame K (μIso F A.obj B.obj) := by
  constructor
  · have eq : ∑ i, ∑ j, (F.map (A.frame.π i) ⊗ₘ F.map (B.frame.π j)) ≫
        μ F (A.frame.label i).rep (B.frame.label j).rep ≫
          F.map (A.frame.ι i ⊗ₘ B.frame.ι j) = μ F A.obj B.obj := by
      simp_rw [← Category.assoc, μ_natural, Category.assoc, ← F.map_comp, tensorHom_comp_tensorHom]
      simp only [← Preadditive.comp_sum, ← F.map_sum, ← tensor_sum, ← sum_tensor,
        total, id_tensorHom_id, F.map_id, Category.comp_id]
    rw [μIso_hom, ← eq]
    refine definedOver_sum fun i => definedOver_sum fun j => ?_
    exact (q.tensorHom (h.map_hom (A.rational.projection i))
      (h.map_hom (B.rational.projection j))).comp ((h.2.2 _ _).1.comp
        (h.map_hom (p.tensorHom (A.rational.inclusion i) (B.rational.inclusion j))))
  · have eq : ∑ i, ∑ j, F.map (A.frame.π i ⊗ₘ B.frame.π j) ≫
        Functor.OplaxMonoidal.δ F (A.frame.label i).rep (B.frame.label j).rep ≫
          (F.map (A.frame.ι i) ⊗ₘ F.map (B.frame.ι j)) =
          Functor.OplaxMonoidal.δ F A.obj B.obj := by
      simp_rw [← Category.assoc, ← Functor.OplaxMonoidal.δ_natural, Category.assoc,
        tensorHom_comp_tensorHom, ← F.map_comp]
      simp only [← Preadditive.comp_sum, ← tensor_sum, ← sum_tensor, ← F.map_sum,
        total, id_tensorHom_id, F.map_id, Category.comp_id]
    rw [μIso_inv, ← eq]
    refine definedOver_sum fun i => definedOver_sum fun j => ?_
    exact (h.map_hom (p.tensorHom (A.rational.projection i) (B.rational.projection j))).comp
      ((h.2.2 _ _).2.comp (q.tensorHom (h.map_hom (A.rational.inclusion i))
        (h.map_hom (B.rational.inclusion j))))

/-- The comparison and unit matrices define a strong monoidal structure
on the descended functor. -/
def core : letI := p.monoidal
    letI := q.monoidal
    h.functor.CoreMonoidal := by
  letI := p.monoidal
  letI := q.monoidal
  exact {
    εIso := AlgebraicTensorCoordinates.DefinedOver.iso _ h.2.1.1 h.2.1.2
    μIso := fun A B => AlgebraicTensorCoordinates.DefinedOver.iso _
      (h.comparison p q A B).1 (h.comparison p q A B).2
    μIso_hom_natural_left := fun f X => Subtype.ext (μ_natural_left F f.val X.obj)
    μIso_hom_natural_right := fun X f => Subtype.ext (μ_natural_right F X.obj f.val)
    associativity := fun X Y Z => Subtype.ext (associativity F X.obj Y.obj Z.obj)
    left_unitality := fun X => Subtype.ext (left_unitality F X.obj)
    right_unitality := fun X => Subtype.ext (right_unitality F X.obj) }

@[instance_reducible] def monoidal : letI := p.monoidal
    letI := q.monoidal
    h.functor.Monoidal :=
  letI := p.monoidal
  letI := q.monoidal
  (h.core p q).toMonoidal

end CatLib.DavydovYetter.TensorFunctorDefinedOver
