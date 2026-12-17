/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:16:38 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Comultiplication
public import CatLib.TensorCategory.Reconstruction.Evaluation

/-! # A tensor comparison on three fibers

EGNO 5.2.1. The two parenthesizations carry an endomorphism of the functor
to the same operator on three factors, up to the vector space associator.
This uses monoidal coherence and naturality at the associator in the source.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd
open CategoryTheory Limits MonoidalCategory Functor.Monoidal
open scoped TensorProduct

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]

set_option backward.isDefEq.respectTransparency false

/-- Compare three fibers by applying the tensorator to the first pair first. -/
def leftTriple (X Y Z : C) :
    (F.obj X ⊗ F.obj Y) ⊗ F.obj Z ≅ F.obj ((X ⊗ Y) ⊗ Z) :=
  whiskerRightIso (μIso F X Y) (F.obj Z) ≪≫ μIso F (X ⊗ Y) Z

/-- Compare three fibers by applying the tensorator to the last pair first. -/
def rightTriple (X Y Z : C) :
    F.obj X ⊗ (F.obj Y ⊗ F.obj Z) ≅ F.obj (X ⊗ (Y ⊗ Z)) :=
  whiskerLeftIso (F.obj X) (μIso F Y Z) ≪≫ μIso F X (Y ⊗ Z)

/-- The associativity axiom for a strong monoidal functor, in terms of the two comparisons. -/
theorem triple_coherence (X Y Z : C) :
    (leftTriple k F X Y Z).hom ≫ F.map (α_ X Y Z).hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ (rightTriple k F X Y Z).hom := by
  simp only [leftTriple, rightTriple, Iso.trans_hom, Category.assoc]
  exact Functor.LaxMonoidal.associativity F X Y Z

/-- Transport a natural endomorphism through the two tensor comparisons. -/
theorem triple_naturality (a : End F) (X Y Z : C) :
    (leftTriple k F X Y Z).hom ≫ a.asHom.app ((X ⊗ Y) ⊗ Z) ≫
        (leftTriple k F X Y Z).inv ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ (rightTriple k F X Y Z).hom ≫
        a.asHom.app (X ⊗ (Y ⊗ Z)) ≫ (rightTriple k F X Y Z).inv := by
  apply (cancel_mono (rightTriple k F X Y Z).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← triple_coherence, Iso.inv_hom_id_assoc, ← a.asHom.naturality,
    ← Category.assoc, triple_coherence, Category.assoc]

variable [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

/-- The left iterated coproduct on two independent endomorphisms, evaluated
on `(x ⊗ y) ⊗ z`. This identity is linear in the original two-tensor. -/
theorem eval_left_iterate {X Y Z : C} (x : F.obj X) (y : F.obj Y) (z : F.obj Z)
    (t : End F ⊗[k] End F) :
    TensorProduct.map (TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y))
        (endEvaluation F Z z) (Algebra.TensorProduct.map (comul k F) (AlgHom.id k (End F)) t) =
      ((μIso F X Y).inv ▷ F.obj Z).hom
        (TensorProduct.map (endEvaluation F (X ⊗ Y) ((μIso F X Y).hom.hom (x ⊗ₜ[k] y)))
          (endEvaluation F Z z) t) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      comul_apply]
    rfl

/-- The corresponding calculation for the right iterated coproduct. -/
theorem eval_right_iterate {X Y Z : C} (x : F.obj X) (y : F.obj Y) (z : F.obj Z)
    (t : End F ⊗[k] End F) :
    TensorProduct.map (endEvaluation F X x)
        (TensorProduct.map (endEvaluation F Y y) (endEvaluation F Z z))
        (Algebra.TensorProduct.map (AlgHom.id k (End F)) (comul k F) t) =
      (F.obj X ◁ (μIso F Y Z).inv).hom
        (TensorProduct.map (endEvaluation F X x)
          (endEvaluation F (Y ⊗ Z) ((μIso F Y Z).hom.hom (y ⊗ₜ[k] z))) t) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      comul_apply]
    rfl

/-- EGNO 5.2.1(i), coassociativity. Evaluate on `x ⊗ (y ⊗ z)` and use
the associativity square after expanding each pair of coproducts. -/
theorem coassoc :
    (Algebra.TensorProduct.assoc k k k (End F) (End F) (End F)).toAlgHom.comp
        ((Algebra.TensorProduct.map (comul k F) (AlgHom.id k (End F))).comp (comul k F)) =
      (Algebra.TensorProduct.map (AlgHom.id k (End F)) (comul k F)).comp (comul k F) := by
  apply AlgHom.ext
  intro a
  apply tensor_ext k F
  intro X Y Z x y z
  simp only [AlgHom.comp_apply]
  change TensorProduct.map _ _ (TensorProduct.assoc k (End F) (End F) (End F)
    (Algebra.TensorProduct.map (comul k F) (AlgHom.id k (End F)) (comul k F a))) = _
  rw [TensorProduct.map_map_assoc, eval_left_iterate, eval_right_iterate, comul_apply, comul_apply]
  exact congrArg (fun f => ModuleCat.Hom.hom f ((x ⊗ₜ[k] y) ⊗ₜ[k] z))
    (triple_naturality k F a X Y Z)

end CatLib.FiberEnd
