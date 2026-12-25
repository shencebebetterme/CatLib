/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:45:50 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Inside
public import CatLib.TensorCategory.DavydovYetter.Cocycles
public import CatLib.CategoryTheory.Homological.Bar.Nonhomogeneous
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Dinatural and reduced complexes

GHS Lemmas 3.13 and 3.15. The dinatural differential is the mate
of the alternating sum. Its value after precomposing a map with
the universal inclusions is given by the monad faces of (3.37).
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
namespace Inputs

variable {C : Type u} {D : Type*} [Category.{v} C] [Category.{w} D] [MonoidalCategory D]
  {F : C ⥤ D} {n : ℕ} {P P' R R' Q : D}

variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [LeftRigidCategory C] [RightRigidCategory D] (p : HopfDouble.Relative F)
  (A B : RelativeCenter F) (n : ℕ)
local notation "T" => Adjunction.toMonad (HopfDouble.Relative.adjunction p)
local notation "Z" => CatLib.MonadBar.term (T)
local notation "a₀" => HopfDouble.Relative.adjunction p
local notation "red" => CatLib.Bar.reduceCochain (a₀) k
local notation "M" => CategoryTheory.Functor.obj (Monad.comparison (a₀))
attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear

/-- The unreduced multilinear coordinates and the reduced monad coordinates. -/
def evaluateEquiv : (Z A.1 n ⟶ B.1) ≃ₗ[k] term k A B n :=
  (red A B n).symm.trans (comparison k p n A B)

theorem evaluateEquiv_apply (f : Z A.1 n ⟶ B.1) :
    (evaluateEquiv k p A B n f).val = evaluate p n A.1 f := by
  obtain ⟨t, rfl⟩ := (red A B n).surjective f
  erw [evaluateEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    comparison_apply, evaluate_reduceCochain]

abbrev dinatTerm : ModuleCat.{max u w} k :=
  ModuleCat.of k (dinat k F n A.1 (𝟙_ D) B.1)

def bendIso : term k A B n ≅ dinatTerm k A B n :=
  (bendEquiv k F n A.1 (𝟙_ D) B.1).toModuleIso

/-- The complex on the submodules of dinatural families. -/
abbrev dinatComplex :=
  CochainTransport.complex (d k p A B) (square k p A B) (bendIso k A B)

/-- GHS Lemma 3.13. -/
def dinatIso : complex k p A B ≅ dinatComplex k p A B :=
  CochainTransport.iso (d k p A B) (square k p A B) (bendIso k A B)

theorem dinatIso_apply (t : term k A B n) :
    ((dinatIso k p A B).hom.f n t).val = bend t.val := rfl

abbrev dinatD := CochainTransport.differential (d k p A B) (bendIso k A B) n

theorem dinatD_apply (g : dinatTerm k A B n) :
    (dinatD k p A B n g).val = bend (differential A B (unbend g.val)) :=
  congrArg bend (d_apply k p A B n ((bendIso k A B n).inv g))

/-- Precompose a morphism with the universal dinatural family. -/
def restrict : (Z A.1 n ⟶ B.1) ≃ₗ[k] dinatTerm k A B n :=
  (evaluateEquiv k p A B n).trans (bendEquiv k F n A.1 (𝟙_ D) B.1)

theorem restrict_apply (f : Z A.1 n ⟶ B.1) (x : Word C n) :
    (restrict k p A B n f).val x = inclusion p n A.1 x ≫ f := by
  change bend (evaluateEquiv k p A B n f).val x = _
  rw [evaluateEquiv_apply, inclusion_comp]

theorem evaluateEquiv_d (f : Z A.1 n ⟶ B.1) :
    d k p A B n (evaluateEquiv k p A B n f) =
      evaluateEquiv k p A B (n+1) (MonadBar.nonhomogeneousD (T) (M A) (M B) k n f) := by
  obtain ⟨t, rfl⟩ := (red A B n).surjective f
  have h : MonadBar.nonhomogeneousD (T) (M A) (M B) k n (red A B n t) =
      red A B (n+1) (CatLib.Bar.d (comonad p).ε (n+1) A ≫ t) :=
    (CatLib.Bar.reduceCochain_d (a₀) k A B n t).symm
  have e (i : ℕ) (y : source p i A ⟶ B) :
      evaluateEquiv k p A B i (red A B i y) = comparison k p i A B y := by
    erw [evaluateEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl
  rw [h, e, e, d_comparison]

theorem restrict_d (f : Z A.1 n ⟶ B.1) :
    dinatD k p A B n (restrict k p A B n f) =
      restrict k p A B (n+1) (MonadBar.nonhomogeneousD (T) (M A) (M B) k n f) := by
  change (bendIso k A B (n+1)).hom (d k p A B n
    ((bendIso k A B n).inv ((bendIso k A B n).hom (evaluateEquiv k p A B n f)))) = _
  rw [Iso.hom_inv_id_apply, evaluateEquiv_d]
  rfl

/-- GHS (3.37) after restriction to the dinatural components. -/
theorem restrict_d_apply (f : Z A.1 n ⟶ B.1) (x : Word C (n+1)) :
    (dinatD k p A B n (restrict k p A B n f)).val x =
      inclusion p (n+1) A.1 x ≫
        ((show Z A.1 (n+1) ⟶ B.1 from MonadBar.initialFaces (T) (M A) n ≫ f) +
          (-1 : ℤ)^(n+1) • (show Z A.1 (n+1) ⟶ B.1 from (T).map f ≫ (M B).a)) := by
  rw [restrict_d, restrict_apply, MonadBar.nonhomogeneousD_apply]

/-- GHS Lemma 3.15 on cochain complexes with the original face convention. -/
def reducedIso :
    ((ModuleCat.uliftFunctor.{u,w} k).mapHomologicalComplex _).obj
      (MonadBar.nonhomogeneous (T) (M A) (M B) k) ≅ dinatComplex k p A B :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => ModuleTransport.component.{u,w} (Y := dinatTerm k A B i) (restrict k p A B i))
    (by
      intro i j h
      change i + 1 = j at h
      subst j
      simp only [CategoryTheory.Functor.mapHomologicalComplex_obj_d, MonadBar.nonhomogeneous, dinatComplex,
        CochainTransport.complex, CochainComplex.of_d]
      ext f : 2
      exact restrict_d k p A B i f.down)

theorem reducedIso_apply (f : Z A.1 n ⟶ B.1) (x : Word C n) :
    ((reducedIso k p A B).hom.f n (ULift.up f)).val x = inclusion p n A.1 x ≫ f :=
  restrict_apply k p A B n f x

end Inputs
end CatLib.DavydovYetter.Bar
