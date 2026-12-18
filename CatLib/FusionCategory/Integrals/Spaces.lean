/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:25:45 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.Actions

/-! # The lines of categorical integrals -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
  [FiniteTensorCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
  {D : C} (hD : IsDistinguishedObject D)

section
variable (D)

/-- The left integrals as a vector space. -/
def left : Submodule k (𝟙_ C ⟶ (I.obj D).1) where
  carrier := {t | LeftInvariant (leftAction a D) (a.counit.app (𝟙_ C)) t}
  zero_mem' := by simp [LeftInvariant]
  add_mem' := by
    intro t u ht hu
    simp only [Set.mem_ofPred_eq, LeftInvariant] at *
    simp [ht,hu]
  smul_mem' := by
    intro r t ht
    simp only [Set.mem_ofPred_eq, LeftInvariant] at *
    simp [ht]

/-- The right integrals as a vector space. -/
def right : Submodule k (𝟙_ C ⟶ (I.obj D).1) where
  carrier := {t | RightInvariant (rightAction a D) (a.counit.app (𝟙_ C)) t}
  zero_mem' := by simp [RightInvariant]
  add_mem' := by
    intro t u ht hu
    simp only [Set.mem_ofPred_eq, RightInvariant] at *
    simp [ht,hu]
  smul_mem' := by
    intro r t ht
    simp only [Set.mem_ofPred_eq, RightInvariant] at *
    simp [ht]
end

include k a hD in
theorem exists_nonzero : ∃ l : I.obj D ⟶ 𝟙_ (Center C), l ≠ 0 :=
  let := hD.1
  (modular_object k a hD D).mpr ⟨Iso.refl D⟩

private theorem dim_one {V : C} (S : Submodule k (𝟙_ C ⟶ V)) (l : V ⟶ 𝟙_ C)
    (h : ∀ g : 𝟙_ C ⟶ 𝟙_ C, ∃! t : 𝟙_ C ⟶ V, t ∈ S ∧ t ≫ l = g) :
    Module.finrank k S = 1 := by
  let := RingCategory.simpleUnit (C := C) k
  let e := (Linear.rightComp k (𝟙_ C) l).comp S.subtype
  have bij : Function.Bijective e := by
    constructor
    · intro x y hxy
      exact Subtype.ext ((h (e y)).unique ⟨x.2,hxy⟩ ⟨y.2,rfl⟩)
    · intro g
      obtain ⟨t,⟨ht,hl⟩,_⟩ := h g
      exact ⟨⟨t,ht⟩,hl⟩
  exact (LinearEquiv.ofBijective e bij).finrank_eq.trans
    (finrank_endomorphism_simple_eq_one k _)

include hD in
/-- Theorem 4.8, formula (4.20). -/
theorem dimensions :
    Module.finrank k (I.obj D ⟶ 𝟙_ (Center C)) = 1 ∧
    Module.finrank k (left k a D) = 1 ∧ Module.finrank k (right k a D) = 1 := by
  obtain ⟨l,nz⟩ := exists_nonzero k a hD
  exact ⟨cointegral_dimension k a hD, dim_one k _ l.f (left_integrals k a hD l nz),
    dim_one k _ l.f (right_integrals k a hD l nz)⟩

end CatLib.FusionCenter.Integrals
