/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:05:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReversePivot

/-! # Transporting two-sided pairings through a tensor functor

For a monoidal functor out of a product of pivotal categories, the
comparisons on the images are natural and tensor-compatible.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PivotalTransport
open CategoryTheory MonoidalCategory FusionCenter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.Monoidal
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  {X Y : C} {A B : D}

@[instance_reducible] def pairCap {X' : C} {A' : D} (t : ExactPairing X X') (u : ExactPairing A A') :
    ExactPairing (X, A) (X', A') where
  coevaluation' := t.coevaluation' ×ₘ u.coevaluation'
  evaluation' := t.evaluation' ×ₘ u.evaluation'
  coevaluation_evaluation' := Prod.ext t.coevaluation_evaluation' u.coevaluation_evaluation'
  evaluation_coevaluation' := Prod.ext t.evaluation_coevaluation' u.evaluation_coevaluation'

def pair (P : Pairings X) (R : Pairings A) : Pairings (X, A) where
  dual := (P.dual, R.dual)
  forward := pairCap P.forward R.forward
  backward := pairCap P.backward R.backward

theorem compatible_pair {P : Pairings X} {Q : Pairings Y} {R : Pairings A} {S : Pairings B}
    {f : X ⟶ Y} {g : Q.dual ⟶ P.dual} {a : A ⟶ B} {b : S.dual ⟶ R.dual}
    (h : Compatible P Q f g) (i : Compatible R S a b) :
    Compatible (pair P R) (pair Q S) (f ×ₘ a) (g ×ₘ b) :=
  ⟨Prod.ext h.forward i.forward, Prod.ext h.backward i.backward⟩

theorem compatible_pair_tensor (P : Pairings X) (Q : Pairings Y) (R : Pairings A)
    (S : Pairings B) :
    Compatible ((pair P R).tensor (pair Q S)) (pair (P.tensor Q) (R.tensor S)) (𝟙 _) (𝟙 _) := by
  constructor <;> simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp]

variable [RightRigidCategory C] [RightRigidCategory D] [RightRigidCategory E]
    (J : C × D ⥤ E) [J.Monoidal] (p : PivotalStructure C) (q : PivotalStructure D)

/-- The comparison on an exterior pair. -/
def exteriorComparison (Z : C × D) : J.obj Z ≅ (doubleDual E).obj (J.obj Z) :=
  (push J (pair (paired p Z.1) (paired q Z.2))).liftIso

theorem exteriorComparison_natural {Z Z' : C × D} (f : Z ⟶ Z') :
    J.map f ≫ (exteriorComparison J p q Z').hom =
      (exteriorComparison J p q Z).hom ≫ (doubleDual E).map (J.map f) := by
  obtain ⟨g, hg⟩ := (compatible_iff _ _ _).mpr (paired_natural p f.1)
  obtain ⟨b, hb⟩ := (compatible_iff _ _ _).mpr (paired_natural q f.2)
  exact push_natural J _ _ _ _ (compatible_pair hg hb)

theorem exteriorComparison_tensor (Z W : C × D) :
    μ J Z W ≫ (exteriorComparison J p q (Z ⊗ W)).hom =
      ((exteriorComparison J p q Z).hom ⊗ₘ (exteriorComparison J p q W).hom) ≫
      (doubleDualTensor (J.obj Z) (J.obj W)).hom ≫ (doubleDual E).map (μ J Z W) := by
  obtain ⟨g, hg⟩ := (compatible_iff _ _ _).mpr (paired_tensor p Z.1 W.1)
  obtain ⟨b, hb⟩ := (compatible_iff _ _ _).mpr (paired_tensor q Z.2 W.2)
  have h := push_natural J _ _ _ _ (compatible_pair hg hb)
  have e := push_natural J _ _ _ _ (compatible_pair_tensor (paired p Z.1) (paired p W.1)
    (paired q Z.2) (paired q W.2))
  change J.map (𝟙 (Z ⊗ W)) ≫ _ = _ ≫ (doubleDual E).map (J.map (𝟙 (Z ⊗ W))) at h
  rw [J.map_id, Category.id_comp, (doubleDual E).map_id, Category.comp_id] at h e
  change _ ≫ (push J (pair (paired p (Z.1 ⊗ W.1)) (paired q (Z.2 ⊗ W.2)))).liftIso.hom = _
  rw [← h, e]
  exact push_tensor J _ _

end CatLib.Frobenius.PivotalTransport
