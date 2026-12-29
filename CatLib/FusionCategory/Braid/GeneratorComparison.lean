/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:23:03 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.PreservesCrossing
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations
public import CatLib.FusionCategory.Frobenius.ActionTower

/-! # Testing braided functors on covering families

In a fusion category, retracts of members of a family need only cover
the simple representatives. Additivity then gives the braiding equation
on both arguments, including arbitrary direct sums.
-/

@[expose] public section
noncomputable section
namespace CatLib.PreservesCrossing
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] {C D : Type*}
    [Category* C] [FusionCategory k C] [BraidedCategory C]
    [Category* D] [FusionCategory k D] [BraidedCategory D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive]

/-- It suffices to test every pair in a family whose retracts cover the simples. -/
theorem of_family {I : Type*} (V : I → C)
    (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (V n)))
    (h : ∀ i j, PreservesCrossing F (V i) (V j)) (X Y : C) :
    PreservesCrossing F X Y := by
  unfold PreservesCrossing
  apply Semisimple.map_ext_simple (F ⋙ tensorRight (F.obj Y))
    (IsMultifusionCategory.semisimple k X)
  intro i f
  apply Semisimple.map_ext_simple (F ⋙ tensorLeft (F.obj i.rep))
    (IsMultifusionCategory.semisimple k Y)
  intro j g
  obtain ⟨n,⟨r⟩⟩ := cover i
  obtain ⟨m,⟨s⟩⟩ := cover j
  have e := (h n m).retract r.i r.r r.retract s.i s.r s.retract
  unfold PreservesCrossing at e
  change F.obj i.rep ◁ F.map g ≫ F.map f ▷ _ ≫ _ = F.obj i.rep ◁ F.map g ≫ F.map f ▷ _ ≫ _
  rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc, μ_natural_assoc,
    ← F.map_comp, braiding_naturality, F.map_comp, ← Category.assoc, e,
    Category.assoc, braiding_naturality_assoc, μ_natural]

/-- Testing the generator suffices if every simple occurs in some tensor
power. The powers can have different parities. -/
theorem of_levels {X : C}
    (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (ActionLink.level X n)))
    (h : PreservesCrossing F X X) (Y Z : C) : PreservesCrossing F Y Z := by
  apply of_family F _ cover _ Y Z
  intro n m
  induction n with
  | zero => exact unit_left _ _
  | succ n hn =>
    refine tensor_left ?_ hn
    clear hn
    induction m with
    | zero => exact unit_right _ _
    | succ m hm => exact h.tensor_right hm

end CatLib.PreservesCrossing

namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- A simple-object cover by tensor powers makes the crossing of one
generator determine a braiding on the given tensor category. -/
theorem braiding_ext_of_levels {k : Type*} [Field k] {C : Type*}
    [Category* C] [FusionCategory k C] {X : C}
    (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (ActionLink.level X n)))
    (b c : BraidedCategory C)
    (h : (@BraidedCategory.braiding C _ _ b X X).hom =
      (@BraidedCategory.braiding C _ _ c X X).hom) : b = c := by
  have eq : @BraidedCategory.braiding C _ _ b = @BraidedCategory.braiding C _ _ c := by
    funext Y Z
    apply Iso.ext
    have p := @PreservesCrossing.of_levels k _ C C _ _ b _ _ c (𝟭 C) _ _ X cover
      (by simpa [PreservesCrossing] using h) Y Z
    simpa [PreservesCrossing] using p
  cases b
  cases c
  congr

end CatLib
