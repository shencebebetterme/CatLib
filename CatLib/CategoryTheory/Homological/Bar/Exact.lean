/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:50:58 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Projective
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-! # Exactness of split relative resolutions

A contraction after applying a faithful additive functor implies
exactness already in the source. There is no need to transport
kernels or cokernels through the functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] (G : C ⥤ C)

section
variable {D : Type*} [Category* D] {U : C ⥤ D} [Preadditive C] [Preadditive D]
  [U.Additive] [U.Faithful]

/-- Exactness detected by a homotopy after applying a faithful functor. -/
theorem exact_of_contract (S : ShortComplex C) [S.HasHomology]
    (r : U.obj S.X₂ ⟶ U.obj S.X₁) (s : U.obj S.X₃ ⟶ U.obj S.X₂)
    (h : r ≫ U.map S.f + U.map S.g ≫ s = 𝟙 (U.obj S.X₂)) : S.Exact := by
  apply S.exact_iff_iCycles_pOpcycles_zero.mpr
  apply U.map_injective
  rw [U.map_comp, U.map_zero, ← id_comp (U.map S.pOpcycles), ← h,
    Preadditive.add_comp, assoc, ← U.map_comp, S.f_pOpcycles, U.map_zero,
    comp_zero, zero_add, assoc, ← assoc, ← U.map_comp, S.iCycles_g, U.map_zero, zero_comp]

variable {G} {ε : G ⟶ 𝟭 C}

omit [U.Additive] in
theorem Splitting.epi (s : Splitting ε U) (X : C) : Epi (d ε 0 X) := by
  constructor
  intro Z f g e
  apply U.map_injective
  have h := s.h 0 X ≫= congrArg U.map e
  erw [U.map_comp, U.map_comp, ← assoc, s.start, id_comp, ← assoc, s.start, id_comp] at h
  exact h

end

variable {D : Type*} [Category* D] {U : C ⥤ D} [Abelian C] [Preadditive D]
  [U.Additive] [U.Faithful] {G} {ε : G ⟶ 𝟭 C}

/-- Split exactness gives ordinary exactness at each positive bar term. -/
theorem Splitting.exact (s : Splitting ε U) (n : ℕ) (X : C) :
    (ShortComplex.mk (d ε (n+1) X) (d ε n X) (d_comp_d ε n X)).Exact :=
  exact_of_contract _ (s.h (n+1) X) (s.h n X) (s.contract n X)

end CatLib.Bar
