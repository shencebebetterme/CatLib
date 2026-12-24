/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:35:47 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Duality
public import CatLib.TensorCategory.DavydovYetter.UnitExtensions
public import CatLib.CategoryTheory.Homological.Relative.CoverUnit
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Davydov–Yetter dimensions from two relative covers

The presentations need not be minimal except in the final degree-two
formula. The finite tensor target suffices given a centralizer.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D]
  {F : C ⥤ D}
open AllowableExact Module
variable (k : Type*) [Field k] [MonoidalCategory C] [RigidCategory C]
  [FiniteTensorCategory k D] [F.Monoidal] (p : HopfDouble.Relative F)
  {K P L Q V : RelativeCenter F} {j : K ⟶ P} {π : P ⟶ 𝟙_ (RelativeCenter F)}
  (h : AllowableExact (RelativeCenter.forget F) j π)
  (pP : IsProjectiveRelativeTo (RelativeCenter.forget F) P)
  {i : L ⟶ Q} {q : Q ⟶ V} (t : AllowableExact (RelativeCenter.forget F) i q)
  (pQ : IsProjectiveRelativeTo (RelativeCenter.forget F) Q)
  (W : RelativeCenter F) (n : ℕ)
local notation "J" => 𝟙_ (RelativeCenter F)
local notation "H" => fun X Y n => HomologicalComplex.homology (complex k p X Y) n

include k p in
/-- There is always a minimal presentation with the required splitting. -/
theorem exists_cover (V : RelativeCenter F) :
    ∃ (P : RelativeCenter F) (q : P ⟶ V), IsRelativeCover (RelativeCenter.forget F) q :=
  exists_relativeCover p.adjunction V (LocallyFinite.finite_length (k := k) _)

include h pP in
theorem finrank_first (V : RelativeCenter F) :
    finrank k (H V W 1) + finrank k (P ⟶ W ⊗ Vᘁ) =
      finrank k (K ⟶ W ⊗ Vᘁ) + finrank k ((J) ⟶ W ⊗ Vᘁ) := by
  rw [← (relativeExtEquiv k p V W 1).finrank_eq]
  exact h.finrank_tensor_first p.adjunction k pP W V

include h pP t pQ in
/-- FGS Corollary 4.10, general coefficients. -/
theorem finrank_higher :
    finrank k (H V W (n+2)) + finrank k (P ⟶ shifted K (W ⊗ Lᘁ) n) =
      finrank k (K ⟶ shifted K (W ⊗ Lᘁ) n) + finrank k ((J) ⟶ shifted K (W ⊗ Lᘁ) n) := by
  rw [← (relativeExtEquiv k p V W _).finrank_eq]
  exact h.finrank_tensor p.adjunction k pP t pQ W n

include h pP in
/-- The specialization to trivial coefficients in every positive degree. -/
theorem finrank_trivial :
    finrank k (H (J) (J) (n+1)) + finrank k (P ⟶ shifted K (J) n) =
      finrank k (K ⟶ shifted K (J) n) + finrank k ((J) ⟶ shifted K (J) n) := by
  rw [← (relativeExtEquiv k p (J) (J) _).finrank_eq]
  exact h.finrank_unit p.adjunction k pP n

include h in
/-- The last formula of Corollary 4.10. Algebraic closure is unnecessary. -/
theorem finrank_second [CharZero k] (c : IsRelativeCover (RelativeCenter.forget F) π) :
    finrank k (H (J) (J) 2) + finrank k (P ⟶ Kᘁ) = finrank k (K ⟶ Kᘁ) := by
  rw [← (relativeExtEquiv k p (J) (J) 2).finrank_eq]
  let := finite_center k p
  let := simple_unit k F
  apply h.finrank_second_of_cover p.adjunction k c
  rw [← End.linearEquiv.finrank_eq, ← (TensorCategory.unitEndEquiv (k := k) (C := D)).toLinearEquiv.finrank_eq,
    Module.finrank_self]

end CatLib.DavydovYetter.Bar
