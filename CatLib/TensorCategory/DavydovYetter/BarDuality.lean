/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:11:42 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.ThroughProjection
public import CatLib.TensorCategory.DavydovYetter.Cocycles
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Rigidity on bar cochains

Equation (45) of Faitg, Gainutdinov and Schweigert, for all degrees.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [RigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (A B : RelativeCenter F)

local notation "G" => comonad p
local notation "R" => CatLib.Bar.augmented (Comonad.ε (comonad p))

variable (m n : ℕ)
local notation "H" => fun X Y n => HomologicalComplex.homology (complex k p X Y) n
local notation "J" => 𝟙_ (RelativeCenter F)

/-- Move the target to the right of the source as a left dual. -/
def barDuality :
    (source p n A ⟶ B) ≃ₗ[k] (source p n (A ⊗ ᘁB) ⟶ J) :=
  (Linear.homCongr k (Iso.refl _) (λ_ B).symm).trans
    ((tensorRightHomLinearEquiv k (source p n A) (ᘁB) B (J)).symm.trans
      (Linear.homCongr k ((projectRight p (ᘁB)).iterate (n+1) A).symm (Iso.refl _)))

theorem barDuality_apply (f : source p n A ⟶ B) :
    barDuality k p A B n f =
      ((projectRight p (ᘁB)).iterate (n+1) A).hom ≫ f ▷ (ᘁB) ≫ ε_ (ᘁB) B := by
  change (((projectRight p (ᘁB)).iterate (n+1) A).hom ≫ (((𝟙 _ ≫ f) ≫ (λ_ B).inv) ▷ (ᘁB) ≫ (α_ _ _ _).hom ≫
    (J) ◁ ε_ (ᘁB) B ≫ (ρ_ _).hom)) ≫ 𝟙 _ = _
  rw [comp_id, id_comp, comp_whiskerRight, assoc]
  congr 2
  simp [← unitors_equal]

theorem barDuality_d (f : source p n A ⟶ B) :
    CatLib.Bar.d (G).ε (n+1) (A ⊗ ᘁB) ≫ barDuality k p A B n f =
      barDuality k p A B (n+1) (CatLib.Bar.d (G).ε (n+1) A ≫ f) := by
  rw [barDuality_apply, barDuality_apply, comp_whiskerRight, assoc]
  exact ((projectRight p (ᘁB)).differential_assoc (n+1) A (f ▷ (ᘁB) ≫ ε_ (ᘁB) B)).symm

/-- Rigidity is an isomorphism of the bar cochain complexes. -/
def barDualityIso :
    CatLib.Bar.complex (G).ε A k B ≅ CatLib.Bar.complex (G).ε (A ⊗ ᘁB) k (J) :=
  HomologicalComplex.Hom.isoOfComponents (fun j => (barDuality k p A B j).toModuleIso)
    (by
      intro i j h
      change i+1 = j at h
      subst j
      simp only [CatLib.Bar.complex, Augmented.complex, CochainComplex.of_d]
      ext f : 2
      exact barDuality_d k p A B i f)

end CatLib.DavydovYetter.Bar
