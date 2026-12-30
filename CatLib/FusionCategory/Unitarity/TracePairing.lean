/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:56:32 +08:00
-/
module

public import CatLib.Models.GradedHilbert.LinearModel
public import CatLib.FusionCategory.Unitarity.PositiveTrace
public import CatLib.TensorCategory.Pivotal.KaroubianIdeal

/-! # Positive Hermitian pairings from pivotal traces

A positive right dimension on each simple is necessary and sufficient for
a dagger giving positive definite trace pairings. This criterion concerns
adjoints on Hom spaces and does not assume that they preserve tensor products.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe v u
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C]

namespace PivotalStructure

/-- The right trace computed after applying a functor gives positive definite
Hermitian forms for the specified adjoints in its source. -/
def PositivePairing (p : PivotalStructure C) {D : Type*} [Category* D] [Preadditive D]
    [DaggerCategory D] (F : D ⥤ C) : Prop :=
  ∀ X Y : D,
    (∀ f g : X ⟶ Y, ∃ a : ℂ,
      p.rightTrace (F.map (f ≫ dagger g)) = a • 𝟙 (𝟙_ C) ∧
      p.rightTrace (F.map (g ≫ dagger f)) = starRingEnd ℂ a • 𝟙 (𝟙_ C)) ∧
    ∀ f : X ⟶ Y, f ≠ 0 → ∃ r : ℝ, 0 < r ∧
      p.rightTrace (F.map (f ≫ dagger f)) = (r : ℂ) • 𝟙 (𝟙_ C)

/-- Pulling the trace back along any faithful additive dagger functor preserves
positivity. Neither fullness nor a tensor structure on the source is needed. -/
theorem positivePairing_of_simple [CStarCategory C] (p : PivotalStructure C)
    (hp : ∀ i : SimpleClass C, ∃ r : ℝ, 0 < r ∧ p.rightTrace (𝟙 i.rep) = (r : ℂ) • 𝟙 (𝟙_ C))
    {D : Type*} [Category* D] [Preadditive D] [DaggerCategory D]
    (F : D ⥤ C) [F.Additive] [F.Faithful] (hF : Unitary.PreservesDagger F) :
    p.PositivePairing F := by
  intro X Y
  have ss := IsMultifusionCategory.semisimple (k := ℂ) (F.obj X)
  constructor
  · intro f g
    rw [F.map_comp, F.map_comp, hF, hF]
    exact (p.rightCyclicTrace ℂ).hermitian_of_simple _ hp ss (F.map f) (F.map g)
  · intro f hf
    rw [F.map_comp, hF]
    exact (p.rightCyclicTrace ℂ).positive_of_simple _ hp ss (F.map f)
      (fun e => hf (F.map_injective (e.trans (F.map_zero X Y).symm)))

/-- The only obstruction to positive trace pairings on the linear category
is already visible on the simple identities. In the reverse direction one
can even take the adjoints of a C*-structure. -/
theorem exists_positivePairing_iff (p : PivotalStructure C) :
    (∃ _ : DaggerCategory C, p.PositivePairing (𝟭 C)) ↔
      ∀ i : SimpleClass C, ∃ r : ℝ, 0 < r ∧ p.rightTrace (𝟙 i.rep) = (r : ℂ) • 𝟙 (𝟙_ C) := by
  constructor
  · rintro ⟨_, h⟩ i
    simpa only [DaggerCategory.dagger_id, Category.id_comp, Functor.id_map] using
      (h i.rep i.rep).2 (𝟙 i.rep) (id_nonzero _)
  · intro h
    let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
    obtain ⟨c⟩ := Semisimple.nonempty_cstar C (IsMultifusionCategory.semisimple (k := ℂ))
    exact ⟨c.toDaggerCategory, p.positivePairing_of_simple h (𝟭 C) (fun _ => rfl)⟩

end PivotalStructure
end CatLib
