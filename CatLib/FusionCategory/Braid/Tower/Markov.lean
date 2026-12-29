/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:46:34 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.ComparisonTrace
public import CatLib.FusionCategory.Symmetric.PowerTrace

/-! # The Markov property for a local operator on a simple tensor factor

Closing the last strand gives a scalar on the simple strand next to it.
The scalar is the ratio of the trace on the square to the dimension of
the strand. The other tensor factors are unrestricted.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory FusionCenter MonoidalLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- The last two adjacent strands, with an arbitrary spectator on the left. -/
def last {C : Type*} [Category* C] [MonoidalCategory C] {X : C}
    (Y : C) (f : X ⊗ X ⟶ X ⊗ X) : (Y ⊗ X) ⊗ X ⟶ (Y ⊗ X) ⊗ X :=
  (α_ Y X X).hom ≫ Y ◁ f ≫ (α_ Y X X).inv

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] (p : PivotalStructure C) {X Y : C}
local notation "tr" => pivotalScalarTrace k p

omit [IsAlgClosed k] in
theorem trace_partial (a : X ⊗ Y ⟶ X ⊗ Y) : tr _ a = tr _ (pivotalPartialRight p a) :=
  congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (trace_partial_right p a)

theorem markov [Simple X] {f : X ⊗ X ⟶ X ⊗ X} {c : k}
    (v : tr (X ⊗ X) f = c * pivotalDimension k p X)
    (a : Y ⊗ X ⟶ Y ⊗ X) : tr _ (last Y f ≫ a ▷ X) = c * tr _ a := by
  obtain ⟨b,h⟩ := (split_of_isAlgClosed C k X).surjective (End.of (pivotalPartialRight p f))
  have eq : pivotalPartialRight p f = b • 𝟙 X := by
    simpa [Algebra.algebraMap_eq_smul_one] using (congrArg End.asHom h).symm
  rw [trace_partial,eq,map_smul,smul_eq_mul,pivotalScalarTrace_id] at v
  have nz : pivotalDimension k p X ≠ 0 := simple_quantumDimension_ne_zero k (X:=X) (p.iso.app X)
  obtain rfl := mul_right_cancel₀ nz v
  rw [trace_partial,pivotalPartialRight_post,last,pivotalPartialRight_whiskerLeft,
    eq,whiskerLeft_smul,whiskerLeft_id,Linear.smul_comp,id_comp,map_smul,smul_eq_mul]

end CatLib.BraidTower
