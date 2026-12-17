/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:30:47 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.FrameCoordinates
public import CatLib.CategoryTheory.Semisimple.TensorFrame
public import CatLib.FusionCategory.Finiteness.MultifusionOrbit

/-!
# Simple matrix coordinates on the space of associators

Fix arbitrary simple decompositions of binary products. A three-cochain
has algebraic entries in the resulting tree bases exactly when this holds
on triples of simples. Such cochains span, by split semisimplicity.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory MonoidalPreadditive Semisimple AlgebraicFrame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] [CharZero k] {C : Type*} [Category* C]
    [MultifusionCategory k C] (D : TensorFrames k C)

theorem projection_defined {X : C} (A : AlgebraicFrame k X) (i : A.index) :
    A.Defined (simple k (A.label i)) (A.π i) := by
  intro j _
  simpa [simple] using A.pairing j i

theorem inclusion_defined {X : C} (A : AlgebraicFrame k X) (i : A.index) :
    (simple k (A.label i)).Defined A (A.ι i) := by
  intro _ j
  simpa [simple] using A.pairing i j

/-- All entries in the two induced tree frames are algebraic. -/
def AlgebraicTriple (t : AssociatorCochain C) : Prop :=
  ∀ {X Y Z : C} (A : AlgebraicFrame k X) (B : AlgebraicFrame k Y) (E : AlgebraicFrame k Z),
    ((A.tensor D B).tensor D E).Defined (A.tensor D (B.tensor D E)) (t.atTriple X Y Z)

/-- Testing triples of simple representatives suffices. -/
theorem algebraicTriple_of_simple (t : AssociatorCochain C)
    (h : ∀ i j l : SimpleClass C,
      (((simple k i).tensor D (simple k j)).tensor D (simple k l)).Defined
        ((simple k i).tensor D ((simple k j).tensor D (simple k l)))
        (t.atTriple i.rep j.rep l.rep)) :
    AlgebraicTriple D t := by
  intro X Y Z A B E
  have eq :
      ∑ i, ∑ j, ∑ l, ((A.π i ⊗ₘ B.π j) ⊗ₘ E.π l) ≫
        t.atTriple (A.label i).rep (B.label j).rep (E.label l).rep ≫
        (A.ι i ⊗ₘ (B.ι j ⊗ₘ E.ι l)) = t.atTriple X Y Z := by
    simp_rw [← Category.assoc, t.natural, Category.assoc, tensorHom_comp_tensorHom]
    simp only [← Preadditive.comp_sum, ← tensor_sum, ← sum_tensor, total, id_tensorHom_id,
      Category.comp_id]
  rw [← eq]
  refine defined_sum fun i => defined_sum fun j => defined_sum fun l => ?_
  exact (((projection_defined A i).tensor D (projection_defined B j)).tensor D
    (projection_defined E l)).comp ((h _ _ _).comp
      ((inclusion_defined A i).tensor D ((inclusion_defined B j).tensor D (inclusion_defined E l))))

variable [IsAlgClosed k]

/-- The algebraic three-cochains span the full cochain space. -/
theorem spanning_algebraicTriple : Spanning k (AlgebraicTriple D) := by
  have := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let ss := IsMultifusionCategory.semisimple (k := k) (C := C)
  let sp := split_of_isAlgClosed C k
  let F := curriedTensorPrePre (𝟭 C)
  let G := curriedTensorPostPost' (𝟭 C)
  let : F.Additive := ⟨by intros; ext; simp [F]⟩
  let : G.Additive := ⟨by intros; ext; simp [G]⟩
  let : F.Linear k := ⟨by intros; ext; simp [F]⟩
  let : G.Linear k := ⟨by intros; ext; simp [G]⟩
  let (X : C) : (F.obj X).Additive := ⟨by intros; ext; simp [F]⟩
  let (X : C) : (G.obj X).Additive := ⟨by intros; ext; simp [G]⟩
  let (X : C) : (F.obj X).Linear k := ⟨by intros; ext; simp [F]⟩
  let (X : C) : (G.obj X).Linear k := ⟨by intros; ext; simp [G]⟩
  let (X Y : C) : ((F.obj X).obj Y).Additive := inferInstanceAs (tensorLeft (X ⊗ Y)).Additive
  let (X Y : C) : ((F.obj X).obj Y).Linear k := inferInstanceAs ((tensorLeft (X ⊗ Y)).Linear k)
  let (X Y : C) : ((G.obj X).obj Y).Additive :=
    inferInstanceAs (tensorLeft Y ⋙ tensorLeft X).Additive
  let (X Y : C) : ((G.obj X).obj Y).Linear k :=
    inferInstanceAs ((tensorLeft Y ⋙ tensorLeft X).Linear k)
  let e := (componentsLinearEquiv k sp ss F G).trans (LinearEquiv.piCongrRight fun i =>
    bilinearComponents k sp ss sp ss (F.obj i.rep) (G.obj i.rep))
  let p (i j l : SimpleClass C) :=
    (((simple k i).tensor D (simple k j)).tensor D (simple k l)).Defined
      ((simple k i).tensor D ((simple k j).tensor D (simple k l)))
  refine Spanning.of_equiv e (q := fun v => ∀ i j l, p i j l (v i j l)) ?_
    (fun t h => algebraicTriple_of_simple D t h)
  let H (i j l : SimpleClass C) := ((i.rep ⊗ j.rep) ⊗ l.rep ⟶ i.rep ⊗ (j.rep ⊗ l.rep))
  refine Spanning.pi (D := fun i => ∀ j l, H i j l) (fun i v => ∀ j l, p i j l (v j l)) (fun _ _ _ => defined_zero _ _)
    fun i => Spanning.pi (D := fun j => ∀ l, H i j l) (fun j v => ∀ l, p i j l (v l)) (fun _ _ => defined_zero _ _)
      fun j => Spanning.pi (p i j) (fun _ => defined_zero _ _) fun _ => spanning _ _

end CatLib.DavydovYetter
