/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:36:06 +08:00
-/
module

public import CatLib.Models.GradedVec.Categories
public import CatLib.TensorCategory.Center.EssentiallySmall
public import CatLib.HopfAlgebra.YetterDrinfeld.TensorCategory
public import CatLib.HopfAlgebra.ComoduleTensor.Deligne

/-! # Existence of the Deligne square of the center of graded spaces

Finite homogeneous bases present every graded object by a finite list of
degrees. This suffices for essential smallness and hence for existence of
the locally finite Deligne square even for an infinite group.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec

open CategoryTheory Limits

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u v
variable (k G : Type u) [Field k]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- All isomorphism classes of graded spaces are represented by finite
families of degrees. -/
theorem essentiallySmall : EssentiallySmall.{u} (GradedVec k G) := by
  let obj : (Σ n : ℕ, Fin n → G) → Skeleton (GradedVec k G) :=
    fun p => toSkeleton (⨁ fun i => line k (p.2 i))
  refine (essentiallySmall_iff _).mpr ⟨small_of_surjective (f := obj) ?_, inferInstance⟩
  intro A
  let V := (fromSkeleton (GradedVec k G)).obj A
  let := Fintype.ofFinite (BasisIndex k V)
  let e := (Fintype.equivFin (BasisIndex k V)).symm
  exact ⟨⟨_, fun i => (e i).1⟩, toSkeleton_eq_iff.mpr ⟨(homogeneousBasisIso k V e).symm⟩⟩

variable [Group G]

local instance : TensorCategory k (GradedVec k G) := TensorCategory.ofExisting k _
attribute [local instance] TensorCategory.center

/-- Existence for EGNO 8.6.2 applied to the center of graded spaces. -/
theorem exists_deligne_center [IsAlgClosed k] :
    ∃ (P : Type (u+1)) (_ : Category.{u} P) (_ : Abelian P) (_ : Linear k P),
      EssentiallySmall.{u} P ∧ LocallyFinite k P ∧ Nonempty
        (DeligneTensorProduct.{u,v} k (Center (GradedVec k G)) (Center (GradedVec k G)) P) := by
  let := essentiallySmall k G
  let := FusionCenter.essentiallySmall_center (GradedVec k G)
  exact exists_deligneTensorProduct k _ _

end CatLib.GradedVec
