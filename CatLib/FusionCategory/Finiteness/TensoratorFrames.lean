/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:41:18 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.AlgebraicCoordinates
public import CatLib.FusionCategory.Finiteness.TensoratorDescent
public import CatLib.CategoryTheory.Semisimple.FunctorFrame

/-!
# Algebraic coordinates for the tensorator equations

The associators of the two categories are algebraic in chosen simple
frames. A linear functor needs only a decomposition on images of simples
for its action on all algebraic matrices to be algebraic. We deduce that
the associativity diagram for tensorators is a quadratic equation with
algebraic coefficients in the induced frames.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory MonoidalPreadditive Semisimple AlgebraicFrame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [MultifusionCategory k C] [MultifusionCategory k D]
    (P : AlgebraicTensorCoordinates k C) (Q : AlgebraicTensorCoordinates k D)
    (F : C ⥤ D) [F.Additive] [F.Linear k] (H : ImageFrames k F)

/-- The components of the two-cochain have algebraic entries in the
chosen tensor product and functor frames. -/
def AlgebraicPair (t : TwoCochain F) : Prop :=
  ∀ {X Y : C} (A : AlgebraicFrame k X) (B : AlgebraicFrame k Y),
    ((A.map F H).tensor Q.binary (B.map F H)).Defined
      ((A.tensor P.binary B).map F H) (t.atPair X Y)

omit [IsAlgClosed k] in
/-- Testing pairs of simple representatives suffices. -/
theorem algebraicPair_of_simple (t : TwoCochain F)
    (h : ∀ i j : SimpleClass C,
      (((simple k i).map F H).tensor Q.binary ((simple k j).map F H)).Defined
        (((simple k i).tensor P.binary (simple k j)).map F H)
        (t.atPair i.rep j.rep)) :
    AlgebraicPair P Q F H t := by
  intro X Y A B
  have eq : ∑ i, ∑ j, (F.map (A.π i) ⊗ₘ F.map (B.π j)) ≫
        t.atPair (A.label i).rep (B.label j).rep ≫ F.map (A.ι i ⊗ₘ B.ι j) = t.atPair X Y := by
    simp_rw [← Category.assoc, t.natural, Category.assoc, ← F.map_comp, tensorHom_comp_tensorHom]
    simp only [← Preadditive.comp_sum, ← F.map_sum, ← tensor_sum, ← sum_tensor,
      total, id_tensorHom_id, F.map_id, Category.comp_id]
  rw [← eq]
  refine defined_sum fun i => defined_sum fun j => ?_
  exact (((projection_defined A i).map F H).tensor Q.binary
    ((projection_defined B j).map F H)).comp ((h _ _).comp
      (((inclusion_defined A i).tensor P.binary (inclusion_defined B j)).map F H))

/-- Extending arbitrary simple components gives a spanning family of
algebraic comparisons. -/
theorem spanning_algebraicPair : Spanning k (AlgebraicPair P Q F H) := by
  have := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let ss := IsMultifusionCategory.semisimple (k := k) (C := C)
  let sp := split_of_isAlgClosed C k
  let (X : C) : ((curriedTensorPre F).obj X).Additive :=
    inferInstanceAs (F ⋙ tensorLeft (F.obj X)).Additive
  let (X : C) : ((curriedTensorPost F).obj X).Additive := inferInstanceAs (tensorLeft X ⋙ F).Additive
  let (X : C) : ((curriedTensorPre F).obj X).Linear k :=
    inferInstanceAs ((F ⋙ tensorLeft (F.obj X)).Linear k)
  let (X : C) : ((curriedTensorPost F).obj X).Linear k :=
    inferInstanceAs ((tensorLeft X ⋙ F).Linear k)
  let e := bilinearComponents k sp ss sp ss (curriedTensorPre F) (curriedTensorPost F)
  let p (i j : SimpleClass C) :=
    (((simple k i).map F H).tensor Q.binary ((simple k j).map F H)).Defined
      (((simple k i).tensor P.binary (simple k j)).map F H)
  refine Spanning.of_equiv e (q := fun v => ∀ i j, p i j (v i j)) ?_
    (fun t h => algebraicPair_of_simple P Q F H t h)
  let T (i j : SimpleClass C) := (F.obj i.rep ⊗ F.obj j.rep ⟶ F.obj (i.rep ⊗ j.rep))
  exact Spanning.pi (D := fun i => ∀ j, T i j) (fun i v => ∀ j, p i j (v j))
    (fun _ _ => defined_zero _ _) fun i => Spanning.pi (p i) (fun _ => defined_zero _ _)
      fun _ => spanning _ _

/-- In such a basis, the actual tensorator associativity equations
satisfy the algebraicity hypothesis of the orbit argument. -/
theorem algebraicCoefficients_associativityForm {ι : Type*}
    (b : Module.Basis ι k (TwoCochain F)) (hb : ∀ i, AlgebraicPair P Q F H (b i)) :
    Affine.AlgebraicCoefficients (associativityForm F k) b := by
  intro w hw
  ext X Y Z
  let A (U : C) := (AlgebraicFrame.nonempty (k := k)
    (IsMultifusionCategory.semisimple (k := k) U)).some
  let V (U : C) := (A U).map F H
  let S := ((V X).tensor Q.binary (V Y)).tensor Q.binary (V Z)
  let T := ((A X).tensor P.binary ((A Y).tensor P.binary (A Z))).map F H
  let L : ThreeCochain F →ₗ[k] ((F.obj X ⊗ F.obj Y) ⊗ F.obj Z ⟶ F.obj (X ⊗ (Y ⊗ Z))) :=
    { toFun := fun t => ((t.app X).app Y).app Z
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  change L w = 0
  apply S.separate T
  intro l hl
  apply hw (l.comp L)
  intro i j
  apply hl
  change S.Defined T ((α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
    F.obj X ◁ (b i).atPair Y Z ≫ (b j).atPair X (Y ⊗ Z) -
    (b i).atPair X Y ▷ F.obj Z ≫ (b j).atPair (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom)
  rw [← id_tensorHom, ← tensorHom_id]
  exact ((Q.assoc (V X) (V Y) (V Z)).comp
    (((V X).defined_id.tensor Q.binary (hb i (A Y) (A Z))).comp
      (hb j (A X) ((A Y).tensor P.binary (A Z))))).sub
    (((hb i (A X) (A Y)).tensor Q.binary (V Z).defined_id).comp
      ((hb j ((A X).tensor P.binary (A Y)) (A Z)).comp
        ((P.assoc (A X) (A Y) (A Z)).map F H)))

end CatLib.DavydovYetter
