/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:18:24 +08:00
-/
module

public import CatLib.Classification.RankFour.PseudoUnitary
public import CatLib.Classification.Invariant
public import CatLib.FusionCategory.Grothendieck.RealizationResize

/-! # The attainable global dimensions in rank four

Away from the Fibonacci square, every categorification can be conjugated
to the Perron dimension. Thus a single realization supplies models of every
admissible dimension, in arbitrary universes. The dimension need not
distinguish all tensor classes in a given row.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.Model
open FusionTable ModelDimension Polynomial TensorCategory
set_option backward.isDefEq.respectTransparency false

universe u v
variable {m : Model} (ne : m ≠ .fibonacciSquared)

include ne

theorem dimension_root (P : Realization ℂ m.table_laws) :
    aeval (globalDim ℂ P.C) (principal m) = 0 :=
  ((perronEquiv ne (Quotient.mk _ P)).1).property

/-- Changing only the scalar structure on any one model attains every
root of the principal factor. -/
theorem dimension_iff_conjugate (P : Realization ℂ m.table_laws) (z : ℂ) :
    aeval z (principal m) = 0 ↔
      ∃ σ : ℂ ≃ₐ[ℚ] ℂ, globalDim ℂ (P.conjugate σ.toRingEquiv).C = z := by
  constructor
  · intro root
    obtain ⟨σ,e⟩ := principal_conjugate m (dimension_root ne P) root
    exact ⟨σ,(conjugate_globalDim (C := P.C) σ.toRingEquiv).trans e⟩
  · rintro ⟨σ,rfl⟩
    exact dimension_root ne (P.conjugate σ.toRingEquiv)

theorem dimension_iff_realized (P : Realization ℂ m.table_laws) (z : ℂ) :
    aeval z (principal m) = 0 ↔
      ∃ Q : Realization.{u,v} ℂ m.table_laws, globalDim ℂ Q.C = z := by
  constructor
  · intro root
    obtain ⟨σ,e⟩ := (dimension_iff_conjugate ne P z).mp root
    let Q := P.conjugate σ.toRingEquiv
    exact ⟨Realization.resize.{u,v} Q,(Realization.resize_equivalent Q).globalDim_eq.trans e⟩
  · rintro ⟨Q,rfl⟩
    exact dimension_root ne Q

/-- The remaining input to a classification by dimension is rigidity
within each fiber. -/
theorem classifiedByDimension (P : Realization ℂ m.table_laws)
    (rigid : ∀ A B : Realization.{u,v} ℂ m.table_laws,
      globalDim ℂ A.C = globalDim ℂ B.C → IsTensorEquivalent ℂ A.C B.C) :
    ClassifiedBy (Realization.tensorSetoid.{u,v} ℂ m.table_laws)
      (fun A => globalDim ℂ A.C) (fun z => aeval z (principal m) = 0) where
  exists_iff := dimension_iff_realized ne P
  equiv_iff A B := (Realization.tensorSetoid_iff A B).trans
    ⟨fun e => e.globalDim_eq,rigid A B⟩

end CatLib.RankFour.Model
