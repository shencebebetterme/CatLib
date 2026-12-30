/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:41:03 +08:00
-/
module

public import CatLib.TensorCategory.Dominance.DefectBound
public import CatLib.CategoryTheory.Linear.LocalEndomorphisms
public import CatLib.TensorCategory.FiniteTensor

/-! # Support of projectives with nonprojective image

A nonzero map from an indecomposable projective to an object with
projective image forces the source to have projective image as well.
The argument works without a projective cover of the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveLifting
open CategoryTheory Category Limits MonoidalCategory Functor.Monoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultitensorCategory k C] [MultitensorCategory k D] (F : C ⥤ D) [F.Monoidal]

theorem image_tensor (X Q : C) (h : Projective (F.obj Q)) :
    Projective (F.obj (X ⊗ Q)) :=
  Projective.of_iso (μIso F X Q) (projective_tensor_left _ _)

theorem tensor_orthogonal {R : C} (h : Orthogonal F R) (X : C) :
    Orthogonal F (X ⊗ R) := by
  intro Q hp a
  apply (tensorLeftHomEquiv R (ᘁX) X Q).injective
  rw [h _ (image_tensor k F _ Q hp) (tensorLeftHomEquiv _ _ _ _ a)]
  simp [tensorLeftHomEquiv]

def sectionOfEpi {U V : C} [Projective V] (f : U ⟶ V) [Epi f] : Retract V U :=
  ⟨Projective.factorThru (𝟙 V) f,f,Projective.factorThru_comp _ _⟩

/-- A projective with local endomorphism ring and nonprojective image
cannot map nontrivially into any object with projective image. -/
theorem cover_orthogonal {P : C} [Projective P] (ind : Indecomposable P)
    (h : ¬ Projective (F.obj P)) : Orthogonal F P := by
  intro Q hp a
  by_contra ha
  let G := P ⊗ (ᘁP)
  have := projective_tensor_right P (ᘁP)
  have := projective_tensor_right G (image a)
  let s := tensorLeftSplitMono G (image.ι a)
  let r : Retract (G ⊗ image a) (G ⊗ Q) := ⟨_,s.retraction,s.id⟩
  have := image_tensor k F G Q hp
  let g := factorThruImage a
  let p : G ⊗ image a ⟶ image a := ε_ (ᘁP) P ▷ image a ≫ (λ_ _).hom
  let u : P ⟶ G ⊗ image a :=
    (ρ_ P).inv ≫ P ◁ η_ (ᘁP) P ≫ (α_ _ _ _).inv ≫ G ◁ g
  have up : u ≫ p = g := by
    dsimp only [u, p, G]
    rw [assoc, assoc, assoc, whisker_exchange_assoc]
    simp
  let v := Projective.factorThru p g
  let e := End.of (u ≫ v)
  have fixed : e.asHom ≫ g = g := by
    change (u ≫ Projective.factorThru p g) ≫ g = g
    rw [assoc, Projective.factorThru_comp, up]
  have : FiniteDimensional k (End P) := End.linearEquiv.symm.finiteDimensional
  have := local_end_of_indecomposable k ind
  have he : IsUnit e := by
    refine (IsLocalRing.isUnit_or_isUnit_of_add_one (show e + (1 - e) = 1 by abel)).resolve_right ?_
    intro unit
    have : IsIso (1 - e).asHom := (isUnit_iff_isIso _).mp unit
    have zero : g = 0 := by
      apply (cancel_epi (1 - e).asHom).mp
      simp [fixed]
    exact ha ((image.fac a).symm.trans (by change g ≫ _ = _; rw [zero,zero_comp]))
  have : IsIso (u ≫ v) := (isUnit_iff_isIso _).mp he
  exact h ((((retractOfComposite u v).trans r).map F).projective)

end CatLib.ProjectiveLifting
