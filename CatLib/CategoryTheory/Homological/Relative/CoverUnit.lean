/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:34:58 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.CoverSecond
public import CatLib.CategoryTheory.Homological.Relative.CompareExtension
public import CatLib.TensorCategory.UnitSelfExtension

/-! # The unit-cover formula in characteristic zero

FGS Corollary 3.6. The ground field need not be algebraically closed.
The target only needs scalar endomorphisms of its tensor unit.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace AllowableExact
open Bar

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Preadditive D]
  {U : C ⥤ D} {L : D ⥤ C} [U.Additive] [U.Faithful]
  [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (a : L ⊣ U) (k : Type*) [Field k] [Linear k C]


open MonoidalCategory
variable [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [MonoidalLinear k C]
  [MonoidalCategory D] [U.Monoidal] {K P V L₀ Q : C}
  {j : K ⟶ P} {π : P ⟶ 𝟙_ C} (h : AllowableExact U j π)
  (p : IsProjectiveRelativeTo U P)
  {i : L₀ ⟶ Q} {q : Q ⟶ V} (t : AllowableExact U i q) (s : IsProjectiveRelativeTo U Q)
  (W : C) (n : ℕ)
open Module

variable [CharZero k] [FiniteAbelianCategory k C] [Simple (𝟙_ C)]
  [Linear k D] [U.Linear k]

include h in
theorem finrank_second_of_cover (c : IsRelativeCover U π)
    (one : finrank k (𝟙_ D ⟶ 𝟙_ D) = 1) :
    finrank k (relativeExt a (𝟙_ C) k (𝟙_ C) 2) + finrank k (P ⟶ Kᘁ) =
      finrank k (K ⟶ Kᘁ) := by
  let : IsMultitensorCategory k C := {}
  let : Subsingleton (relativeExt a (𝟙_ C) k (𝟙_ C) 1) := by
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨Y, i, q, e, rfl⟩ := exists_extensionClass a k x
    exact (e.extensionClass_eq_zero a k).mpr (UnitExtension.split k i q e.zero e.exact)
  have one' : finrank k (U.obj (𝟙_ C) ⟶ U.obj (𝟙_ C)) = 1 := by
    let e := (Functor.Monoidal.εIso U).symm
    exact (Linear.homCongr k e e).finrank_eq.trans one
  exact h.finrank_second a k one' c (LocallyFinite.finite_length (k := k) P)

end AllowableExact

end CatLib
