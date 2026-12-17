/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:07:22 +08:00
-/
module

public import CatLib.TwoCategory.Center.Braiding
public import CatLib.TwoCategory.Gray.Braided.Symmetry

/-! # Monodromy and the obstruction to syllepsis

The existence of individual contractions is weaker than a coherent
syllepsis. Here it can already be obstructed by the cocycle at a
single pair of objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

variable {G K : Type*} [Group G] [AddCommGroup K]
local notation "C" => Z₁ G K
local notation "T" => gray (I := Unit) (G := G) (K := K) (L := Central (MonoidHom.id G))
local notation "Ω" => Central (MonoidHom.id G)

/-- The two objects centralize one another at the level of 1-cells. -/
def Centralizes (X Y : C) :=
  Nonempty (cross X Y ≫ cross Y X ≅ 𝟙 (product X Y))

theorem centralizes_iff (X Y : C) :
    Centralizes X Y ↔ ∀ a, commutator X Y.label a + commutator Y X.label a = 0 := by
  constructor
  · rintro ⟨m⟩ a
    exact congrArg (fun f : product X Y ⟶ product X Y => f.cmp () () a) (gauge_eq m.hom)
  · intro h
    exact ⟨Change.zeroIso (Gauge.ext (funext fun _ => funext fun _ => funext h))⟩

/-- Trivial cocycles test the first obstruction independently of the second. -/
theorem transparent_iff (X : C) :
    (∀ Y, Centralizes X Y) ↔
      (∀ w a, commutator X w a = 0) ∧ (∀ (Y : C) a, commutator Y X.label a = 0) := by
  constructor
  · intro h
    have left : ∀ w a, commutator X w a = 0 := by
      intro w a
      have e := (centralizes_iff X (trivial w)).mp (h _) a
      change commutator X w a + (0 - 0) = 0 at e
      simpa using e
    refine ⟨left, fun Y a => ?_⟩
    simpa only [left, zero_add] using (centralizes_iff X Y).mp (h Y) a
  · rintro ⟨p, q⟩ Y
    exact (centralizes_iff X Y).mpr fun a => by rw [p, q, zero_add]

/-- A nonzero commutator rules out even the existence of a syllepsis. -/
theorem no_syllepsis (X : C) (w : Ω) (a : G) (h : commutator X w a ≠ 0) :
    IsEmpty (Gray.Syllepsis (braiding (G := G) (K := K))) :=
  ⟨fun s => h (((transparent_iff X).mp fun Y => ⟨s.contraction.cell X Y⟩).1 w a)⟩

/-- A nonzero commutator also prevents equivalence to the trivial cocycle. -/
theorem distinguished (X : C) (w : Ω) (a : G) (h : commutator X w a ≠ 0) :
    IsEmpty (X ⟶ trivial X.label) :=
  ⟨fun f => h ((commutator_invariant f w a).trans (sub_self _))⟩

end CatLib.TwoCategory.HigherCenter
