/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:40:12 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.LiftingDefect
public import CatLib.CategoryTheory.Abelian.ProjectiveClasses
public import CatLib.CategoryTheory.Abelian.IndecomposableDecomposition

/-! # Uniform control by the lifting defect

On projectives admitting no nonzero map to objects with projective image,
a single test object gives a uniform bound on all Hom dimensions into it.
No splitting hypothesis on the simples is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveLifting
open CategoryTheory Category Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    [FiniteAbelianCategory k D] (F : C ⥤ D)

def Orthogonal (R : C) : Prop :=
  ∀ (Q : C), Projective (F.obj Q) → ∀ a : R ⟶ Q, a = 0

variable [F.Additive]

section
variable [LocallyFinite k C]

/-- A single test object controls the defect whenever it contains, up to
retracts, the images of all indecomposable summands in question. -/
theorem bound_of_summands (Y : D) (R : C) (ho : Orthogonal F R)
    (small : ∀ Z : C, Indecomposable Z → Retract Z R → Nonempty (Retract (F.obj Z) Y)) :
    size k Y (F.obj R) ≤ size k Y Y * defect k Y (F.obj R) := by
  obtain ⟨n,V,h,⟨e⟩⟩ :=
    (LocallyFinite.finite_length (k := k) R).exists_indecomposable_decomposition
  let a := F.mapIso e ≪≫ F.mapBiproduct V
  rw [size_iso k Y a, defect_iso k Y a, size_biproduct, defect_biproduct, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨r⟩ := small (V j) (h j)
    ((Retract.mk (biproduct.ι V j) (biproduct.π V j) (by simp)).trans (Retract.ofIso e.symm))
  have bad : ¬ Projective (F.obj (V j)) := by
    intro p
    have z := ho _ p (e.hom ≫ biproduct.π V j)
    exact (h j).1 (IsZero.of_epi_eq_zero _ z)
  exact (size_epi k Y r.r).trans (Nat.le_mul_of_pos_right _ (positive k Y r bad))

end

variable [FiniteAbelianCategory k C] (P : SimpleProjectiveCovers C)

include k in
theorem cover_summands (R : C) [Projective R] :
    ∃ (n : ℕ) (v : Fin n → SimpleClass C), Nonempty (R ≅ ⨁ fun j => P.obj (v j)) := by
  obtain ⟨n,V,h,⟨e⟩⟩ :=
    (LocallyFinite.finite_length (k := k) R).exists_indecomposable_decomposition
  have hp : ∀ j, Projective (V j) := fun j =>
    Retract.projective ((Retract.mk (biproduct.ι V j) (biproduct.π V j)
      (by simp)).trans (Retract.ofIso e.symm))
  choose v hv using fun j => P.exists_iso_cover k (V j) (h j)
  exact ⟨n,v,⟨e ≪≫ biproduct.mapIso (fun j => (hv j).some)⟩⟩

theorem bound :
    ∃ (Y : D) (b : ℕ), (∀ i, Nonempty (Retract (F.obj (P.obj i)) Y)) ∧
      ∀ (R : C), Projective R → Orthogonal F R →
        size k Y (F.obj R) ≤ b * defect k Y (F.obj R) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let W := fun i => F.obj (P.obj i)
  let Y := ⨁ W
  let r : ∀ i, Retract (W i) Y := fun i => ⟨biproduct.ι W i, biproduct.π W i, by simp⟩
  refine ⟨Y, size k Y Y, fun i => ⟨r i⟩, ?_⟩
  intro R hp ho
  apply bound_of_summands k F Y R ho
  intro Z h u
  have := u.projective
  obtain ⟨i, ⟨e⟩⟩ := P.exists_iso_cover k Z h
  exact ⟨(Retract.ofIso (F.mapIso e)).trans (r i)⟩

end CatLib.ProjectiveLifting
