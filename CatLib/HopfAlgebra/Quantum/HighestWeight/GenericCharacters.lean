/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:46:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.GrothendieckFaithful
public import CatLib.CategoryTheory.Semisimple.Projective
public import CatLib.HopfAlgebra.Quantum.HighestWeight.GenericImage

/-! # Restricting ordinary characters along a fully faithful tensor functor

A fully faithful additive functor into the generic finite-type category
reflects semisimplicity, so it is automatically exact. If it is strong
monoidal, its ordinary characters separate all virtual classes of the source.
-/

@[expose] public section
namespace CatLib.QuantumGroup.FiniteTypeOne
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts

universe u
variable {k I : Type u} [Field k] [Fintype I] [IsAlgClosed k] {D : Datum k I}
  (hq : ¬ IsOfFinOrder D.q) (hD : D.IsFiniteType) (h₂ : (2 : k) ≠ 0)
  {C : Type*} [Category* C] [Abelian C]

include hq hD h₂ in
theorem exact_of_full (F : C ⥤ FiniteTypeOne D) [F.Additive] [F.Full] [F.Faithful] :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  let := abelian D hq
  exact Semisimple.exact_of_semisimple (semisimple_of_full hq hD h₂ F) F

variable [MonoidalCategory C] (F : C ⥤ FiniteTypeOne D)
  [F.Additive] [F.Full] [F.Faithful] [F.Monoidal]

/-- The inclusion induces an embedding of representation rings. -/
theorem map_injective_of_full :
    letI := (exact_of_full hq hD h₂ F).1
    letI := (exact_of_full hq hD h₂ F).2
    Function.Injective (GrothendieckRing.map F) := by
  obtain ⟨_, _⟩ := exact_of_full hq hD h₂ F
  refine GrothendieckRing.map_injective_of_full F fun X Y h => ?_
  rw [← formalCharacter_eq_iff hq hD h₂, ← characterRingHom_of, ← characterRingHom_of, h]

/-- The character of the image distinguishes virtual objects of the source. -/
theorem characterRingHom_comp_injective :
    letI := (exact_of_full hq hD h₂ F).1
    letI := (exact_of_full hq hD h₂ F).2
    Function.Injective ((characterRingHom hq).comp (GrothendieckRing.map F)) :=
  (characterRingHom_injective hq hD h₂).comp (map_injective_of_full hq hD h₂ F)

end CatLib.QuantumGroup.FiniteTypeOne
