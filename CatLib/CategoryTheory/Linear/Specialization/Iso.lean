/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:33:57 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Specialization.Morphism

/-! # Descent of isomorphism over an algebraically closed field -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarExtension
open CategoryTheory MonoidalCategory LinearTensorProduct Filter
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {K L C : Type*} [Field K] [Field L] [Algebra K L]
  [Category* C] [Preadditive C] [Linear K C] {X Y Z U : C}
local notation "J" => of K L C

theorem iso_descent [IsAlgClosed K] (e : (J).obj X ≅ (J).obj Y) :
    Nonempty (X ≅ Y) := by
  obtain ⟨s,a,b⟩ := ((Specializes.eventually e.hom).and
    (Specializes.eventually e.inv)).exists
  obtain ⟨φ⟩ := Specializes.point (K:=K) s
  obtain ⟨f,h⟩ := a φ
  obtain ⟨g,t⟩ := b φ
  have u := h.comp t
  have v := t.comp h
  rw [e.hom_inv_id,← (J).map_id] at u
  rw [e.inv_hom_id,← (J).map_id] at v
  exact ⟨⟨f,g,u.unique (.constant φ _),v.unique (.constant φ _)⟩⟩

end CatLib.ScalarExtension
