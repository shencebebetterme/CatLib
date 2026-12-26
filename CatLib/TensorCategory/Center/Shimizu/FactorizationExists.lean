/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The functor on the Deligne square into the centre exists, and transparent objects are unit sums
when it is full.
-/
public import CatLib.TensorCategory.Center.Shimizu.CentralLifts
public import CatLib.TensorCategory.Center.Shimizu.TransparentPairing
public import CatLib.TensorCategory.Factorizable

@[expose] public section
open CatLib
/-! # The functor from the Deligne square to the Drinfeld centre -/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

/-- The functor of two variables `(X, Y) ↦ (X ⊗ Y, σ)` is right exact linear in each variable. -/
theorem isRightExactBilinear_factorizationBifunctor {k : Type w} [Field k] {C : Type (v + 1)}
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C] :
    IsRightExactBilinear k (factorizationBifunctor C) :=
  isRightExactBilinear_centralLifts

variable {k : Type w} [Field k]

section Finite

variable {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [AdmitsFiniteAbelian k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- For a braided finite linear rigid category the functor `G : C ⊠ C^rev ⥤ Z(C)` exists. -/
theorem exists_isFactorizationFunctor (hrig : Nonempty (RigidCategory C)) :
    ∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
      (T : C ⥤ C ⥤ P) (G : P ⥤ DrinfeldCenter C), IsFactorizationFunctor k T G := by
  obtain ⟨_⟩ := hrig
  obtain ⟨a, ha⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  obtain ⟨P, _, _, _, T, -, hT⟩ := AdmitsFiniteAbelian.exists_isDeligneTensorProduct k C C
  obtain ⟨G, ⟨h₁, h₂, h₃⟩, hiso⟩ := hT.exists_postcomp_iso
    (DrinfeldCenter.exists_abelian_and_exact_forget C).1
    (isRightExactBilinear_factorizationBifunctor (k := k) (C := C))
  exact ⟨P, inferInstance, inferInstance, inferInstance, T, G, ⟨hT, h₁, h₂, h₃, hiso⟩⟩

variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]
variable {T : C ⥤ C ⥤ P} {G : P ⥤ DrinfeldCenter C}

end Finite

end CatLib.TensorCategory
