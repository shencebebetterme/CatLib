/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Monad.HopfMonad.Bimonad
public import CatLib.CategoryTheory.Monoidal.Bimonad.Hopf
public import CatLib.CategoryTheory.Monoidal.Bimonad.FusionRigidity
public import CatLib.CategoryTheory.Monoidal.Bimonad.RMatrix.Classification
public import CatLib.CategoryTheory.Monoidal.StrictFunctor
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Fusion, antipodes and the exchange equations for a Hopf monad

The two fusion operators make sense without duals. In the presence of
duals, their invertibility is equivalent to the existence of the two
antipodes. For an exchange on the base category one can check the two
hexagons before introducing the braiding on Eilenberg–Moore algebras.
-/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Category
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C} [IsBimonad T]

theorem hopf_iff_fusion [RigidCategory C] (T : Monad C) [IsBimonad T] :
    Hopf T ↔ LeftFusionInvertible T ∧ RightFusionInvertible T := by
  rw [Hopf, left_unary_iff, right_unary_iff]

namespace Exchange

variable (R : Exchange T)

/-- The two normalization equations of Bruguières–Virelizier, §2. -/
structure Normalized : Prop where
  unit_left (X : C) :
    R.app (𝟙_ C) X ≫ T.obj X ◁ η T.toFunctor ≫ (ρ_ (T.obj X)).hom = (λ_ X).hom ≫ T.η.app X
  unit_right (X : C) :
    R.app X (𝟙_ C) ≫ η T.toFunctor ▷ T.obj X ≫ (λ_ (T.obj X)).hom = (ρ_ X).hom ≫ T.η.app X

/-- The reverse hexagon, with associators on the right hand side. -/
theorem reverse_of_tensor_left (h : ∀ X Y Z : C,
    R.app (X ⊗ Y) Z ≫ T.obj Z ◁ δ T.toFunctor X Y =
      (α_ X Y Z).hom ≫ X ◁ R.app Y Z ≫ (α_ X (T.obj Z) (T.obj Y)).inv ≫
        R.app X (T.obj Z) ▷ T.obj Y ≫ (T.μ.app Z ▷ T.obj X) ▷ T.obj Y ≫
          (α_ (T.obj Z) (T.obj X) (T.obj Y)).hom) : R.Reverse := by
  intro X Y Z
  rw [id_tensorHom, ← assoc (R.app _ _), h]
  simp only [assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, comp_id]

/-- The forward hexagon, with associators on the right hand side. -/
theorem forward_of_tensor_right (h : ∀ X Y Z : C,
    R.app X (Y ⊗ Z) ≫ δ T.toFunctor Y Z ▷ T.obj X =
      (α_ X Y Z).inv ≫ R.app X Y ▷ Z ≫ (α_ (T.obj Y) (T.obj X) Z).hom ≫
        T.obj Y ◁ R.app (T.obj X) Z ≫ T.obj Y ◁ T.obj Z ◁ T.μ.app X ≫
          (α_ (T.obj Y) (T.obj Z) (T.obj X)).inv) : R.Forward := by
  intro X Y Z
  rw [tensorHom_id, ← assoc (R.app _ _), h]
  simp only [assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, comp_id]

end Exchange

namespace RMatrix

/-- Restriction to free algebras recovers the specified exchange. -/
theorem ofBraiding_R (b : BraidedCategory T.Algebra) (R : Exchange T)
    (h : ∀ M N : T.Algebra, (b.braiding M N).hom.f = R.sharp.app M N) :
    (ofBraiding b).R = R := by
  have e : family b = R.sharp := by ext M N; exact h M N
  change (family b).flat = R
  rw [e, Exchange.sharp_flat]

theorem ofBraiding_braiding (b : BraidedCategory T.Algebra) :
    (ofBraiding b).braiding = b :=
  (classification T).apply_symm_apply b

variable {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]

/-- The comparison keeps its monoidal constraints under classification. -/
@[instance_reducible] noncomputable def ofBraiding_braided
    (b : BraidedCategory T.Algebra) (F : A ⥤ T.Algebra)
    (f : letI := b; F.Braided) :
    letI := (ofBraiding b).braiding; F.Braided := by
  rw [ofBraiding_braiding]
  exact f

theorem ofBraiding_strict (b : BraidedCategory T.Algebra) (F : A ⥤ T.Algebra)
    (h : letI := b; ∃ _ : F.Braided, StrictMonoidal F) :
    letI := (ofBraiding b).braiding; ∃ _ : F.Braided, StrictMonoidal F := by
  rw [ofBraiding_braiding]
  exact h

end RMatrix
end CatLib.Bimonad
