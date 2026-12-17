/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:20:54 +08:00
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! # Transporting cochain complexes along degreewise isomorphisms

For a family `e n : U n ≅ V n`, conjugate each differential to obtain
a cochain complex on `V`, together with the chain isomorphism and its
induced isomorphism on cohomology. This works for both `ℕ` and `ℤ`
gradings and requires no additive structure beyond zero morphisms.
-/

@[expose] public section
namespace CatLib.CochainTransport
open CategoryTheory Limits

variable {C : Type*} [Category* C] {ι : Type*} [AddRightCancelSemigroup ι] [One ι]
  {U V : ι → C} (d : ∀ n, U n ⟶ U (n + 1))

/-- The differential on `V` is the conjugate `eₙ⁻¹ ≫ dₙ ≫ eₙ₊₁`. -/
def differential (e : ∀ n, U n ≅ V n) (n : ι) : V n ⟶ V (n + 1) :=
  (e n).inv ≫ d n ≫ (e (n + 1)).hom

variable [HasZeroMorphisms C] (sq : ∀ n, d n ≫ d (n + 1) = 0) (e : ∀ n, U n ≅ V n)

include sq in
/-- The two middle isomorphisms cancel, so the conjugated maps square to zero. -/
theorem differential_sq (n : ι) : differential d e n ≫ differential d e (n + 1) = 0 := by
  simp only [differential, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (d n), sq, zero_comp, comp_zero]

variable [DecidableEq ι]

/-- The transported complex has `V n` in degree `n`. -/
abbrev complex : CochainComplex C ι :=
  CochainComplex.of V (differential d e) (differential_sq d sq e)

/-- The component at `n` of the chain isomorphism is `e n`. -/
def iso : CochainComplex.of U d sq ≅ complex d sq e :=
  HomologicalComplex.Hom.isoOfComponents e (by
    intro i j hij
    change i + 1 = j at hij
    subst j
    simp only [complex, CochainComplex.of, CochainComplex.of_d, differential,
      Iso.hom_inv_id_assoc])

@[simp] theorem iso_hom_f (n : ι) : (iso d sq e).hom.f n = (e n).hom := rfl

@[simp] theorem iso_inv_f (n : ι) : (iso d sq e).inv.f n = (e n).inv := rfl

/-- The change of cochains induces an isomorphism `Hⁿ(U) ≅ Hⁿ(V)`. -/
noncomputable def homologyIso (n : ι) [(CochainComplex.of U d sq).HasHomology n]
    [(complex d sq e).HasHomology n] :
    (CochainComplex.of U d sq).homology n ≅ (complex d sq e).homology n :=
  HomologicalComplex.homologyMapIso (iso d sq e) n

/-- A zero-preserving functor applied to `CochainComplex.of` yields
the complex of mapped differentials, with identity components. -/
def mapOfIso {D : Type*} [Category* D] [HasZeroMorphisms D] (F : C ⥤ D)
    [F.PreservesZeroMorphisms] :
    (F.mapHomologicalComplex _).obj (CochainComplex.of U d sq) ≅
      CochainComplex.of (fun n => F.obj (U n)) (fun n => F.map (d n))
        (fun n => by rw [← F.map_comp, sq, F.map_zero]) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    change i + 1 = j at hij
    subst j
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id,
      Functor.mapHomologicalComplex_obj_d, CochainComplex.of, CochainComplex.of_d])

end CatLib.CochainTransport
