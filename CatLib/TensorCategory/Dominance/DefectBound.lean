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
    [FiniteAbelianCategory k C] [FiniteAbelianCategory k D] (F : C ⥤ D)

def Orthogonal (R : C) : Prop :=
  ∀ (Q : C), Projective (F.obj Q) → ∀ a : R ⟶ Q, a = 0

variable [F.Additive] (P : SimpleProjectiveCovers C)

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
  let b := ∑ i, size k Y (W i)
  let r : ∀ i, Retract (W i) Y := fun i => ⟨biproduct.ι W i, biproduct.π W i, by simp⟩
  refine ⟨Y,b,fun i => ⟨r i⟩,?_⟩
  intro R hp ho
  obtain ⟨n,v,⟨e⟩⟩ := cover_summands k P R
  let V := fun j => P.obj (v j)
  let a := F.mapIso e ≪≫ F.mapBiproduct V
  rw [size_iso k Y a,defect_iso k Y a,size_biproduct,defect_biproduct,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h : ¬ Projective (W (v j)) := by
    intro h
    have z := ho _ h (e.hom ≫ biproduct.π V j)
    exact ((P.isCover (v j)).indecomposable k).1 (IsZero.of_epi_eq_zero _ z)
  exact le_trans (Finset.single_le_sum (f := fun i => size k Y (W i))
    (fun i _ => Nat.zero_le _) (Finset.mem_univ (v j)))
    (Nat.le_mul_of_pos_right b (positive k Y (r (v j)) h))

end CatLib.ProjectiveLifting
