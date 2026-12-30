/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:24:11 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.CondensationCriterion
public import CatLib.FusionCategory.Fermionic.Sixteen

/-! # Properties of super-Witt representatives

Scalar extension and minimal modular extensions identify compatible
properties of representatives on the two sides of base change. If a
property is stable under condensation, it can be tested on any minimal
representative without considering all presentations of a class.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory CondensableAlgebraClass
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

/-- An image subgroup described in terms of representatives. The only
transport hypotheses are extension by sVec and passage to a minimal
nondegenerate extension. -/
theorem mem_map_iff_representative (S : AddSubgroup (WittGroup ℂ))
    (P : Witt.Model ℂ → Prop) (Q : Model ℂ → Prop)
    (rep : ∀ a, a ∈ S ↔ ∃ X, Witt.classOf X = a ∧ P X)
    (split : ∀ X, P X → Q X.tensorSVec)
    (lift : ∀ B X, Fermionic.Extends B X → Q B → P X)
    {x : SuperWittGroup ℂ} :
    x ∈ S.map (baseChange ℂ) ↔ ∃ B : Model ℂ, classOf B = x ∧ Q B := by
  constructor
  · rintro ⟨a,u,rfl⟩
    obtain ⟨X,rfl,h⟩ := (rep a).mp u
    exact ⟨X.tensorSVec,(baseChange_classOf X).symm,split X h⟩
  · rintro ⟨B,rfl,h⟩
    obtain ⟨X,e⟩ := Fermionic.exists_extension B
    exact ⟨Witt.classOf X,(rep _).mpr ⟨X,rfl,lift B X e h⟩,e.baseChange⟩

/-- An equivalence-invariant property preserved by maximal condensation
can be tested on the completely anisotropic representative. -/
theorem representative_iff_minimal {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (X : Model k) (a : IsCompletelyAnisotropic k X.C) (P : Model k → Prop)
    (transport : ∀ Y Z : Model k, LinearBraidedEquivalence k Y.C Z.C → P Y → P Z)
    (step : ∀ Y, P Y → ∀ (A : Y.C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A),
      IsMax (of h) → P (Y.condense A h)) :
    (∃ Y : Model k, classOf Y = classOf X ∧ P Y) ↔ P X := by
  refine ⟨?_,fun h => ⟨X,rfl,h⟩⟩
  rintro ⟨Y,e,p⟩
  obtain ⟨A,m,h,t⟩ := CondensableAlgebraClass.exists_maximal k Y.C
  obtain ⟨E⟩ := anisotropic_unique ((condensation Y A h).symm.trans e)
    ((condense_anisotropic_iff Y h).mpr t) a
  exact transport _ X E (step Y p A h t)

end CatLib.SuperWitt
