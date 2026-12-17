/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:18:19 +08:00
-/
module

public import CatLib.CategoryTheory.RetractImage
public import CatLib.CategoryTheory.Abelian.Finite
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.LinearAlgebra.Dimension.Free

/-! # Testing equivalences on a separator

In a Hom-finite abelian category a projective object is a summand of a
finite sum of copies of any separator. Thus in the semisimple case, fullness
and essential surjectivity can be tested using a single generator.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  {P : C}

include k in
/-- If `P` separates maps, every projective `X` with finite-dimensional
`Hom(P,X)` is a summand of a finite sum of copies of `P`. -/
theorem projective_retract_of_separator [Linear k C] (sep : IsSeparator P) (X : C)
    [FiniteDimensional k (P ⟶ X)] [Projective X] :
    ∃ n : ℕ, Nonempty (Retract X (⨁ fun _ : Fin n => P)) := by
  classical
  let b := Module.finBasis k (P ⟶ X)
  let p := biproduct.desc b
  have ep : Epi p := by
    apply Preadditive.epi_of_cancel_zero
    intro Y f z
    apply (Preadditive.isSeparator_iff P).mp sep
    intro a
    have entry (j) : b j ≫ f = 0 := by
      simpa [p, ← Category.assoc] using congrArg (biproduct.ι (fun _ => P) j ≫ ·) z
    rw [← b.sum_repr a, Preadditive.sum_comp]
    simp [Linear.smul_comp, entry]
  exact ⟨_, ⟨⟨Projective.factorThru (𝟙 X) p, p, Projective.factorThru_comp _ _⟩⟩⟩

variable (F : C ⥤ D) [F.Additive]

include k in
/-- Surjectivity of `Hom(P,Y) → Hom(FP,FY)` for all `Y` implies fullness
if the source consists of projectives and `P` separates morphisms. -/
theorem full_of_separator [Linear k C] [∀ X, FiniteDimensional k (P ⟶ X)]
    [∀ X : C, Projective X] (sep : IsSeparator P)
    (lift : ∀ Y : C, Function.Surjective (F.map : (P ⟶ Y) → (F.obj P ⟶ F.obj Y))) :
    F.Full := by
  classical
  constructor
  intro X Y a
  obtain ⟨n,⟨s⟩⟩ := projective_retract_of_separator k sep X
  let V (_ : Fin n) := P
  choose f hf using fun i => lift Y (F.map (biproduct.ι V i) ≫ F.map s.r ≫ a)
  have eq : F.map (biproduct.desc f) = F.map s.r ≫ a := by
    apply (cancel_epi (F.mapBiproduct V).inv).mp
    apply biproduct.hom_ext'
    intro i
    simp only [Functor.mapBiproduct_inv, biproduct.ι_desc_assoc, ← F.map_comp, biproduct.ι_desc]
    simpa only [F.map_comp] using hf i
  exact ⟨s.i ≫ biproduct.desc f, by rw [F.map_comp, eq, ← F.map_comp_assoc, s.retract,
    F.map_id, Category.id_comp]⟩

include k in
/-- If `FP` separates morphisms in a category of projectives, every target
object is a summand of a finite sum of copies of `FP`. -/
theorem essSurj_of_separator [Linear k D] [∀ Y, FiniteDimensional k (F.obj P ⟶ Y)]
    [∀ Y : D, Projective Y] (sep : IsSeparator (F.obj P)) (ff : F.FullyFaithful) :
    F.EssSurj := by
  constructor
  intro Y
  obtain ⟨n,⟨s⟩⟩ := projective_retract_of_separator k sep Y
  exact mem_essImage_of_retract ff (s.trans (Retract.ofIso
    (F.mapBiproduct (fun _ : Fin n => P)).symm))

end CatLib
