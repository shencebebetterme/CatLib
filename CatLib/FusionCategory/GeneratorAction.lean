/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:43:40 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ModuleTables
public import CatLib.FusionCategory.Grading.FaithfulSimple
public import CatLib.FusionRing.GeneratorAction

/-! # Connected module graphs of tensor generators -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [Fintype (SimpleClass M)] (ss : ∀ m : M, IsFiniteSemisimple m)

local notation "J" => SimpleClass M
local notation "I" => SimpleClass C

include ss in
theorem moduleActionMatrix_symm {X : C} (sd : Xᘁ ≅ X) :
    (moduleActionMatrix (M:=M) k X).IsSymm := by
  rw [Matrix.IsSymm,← moduleActionMatrix_rightDual k ss,← moduleActionRepresentation_of k ss,
    ← moduleActionRepresentation_of k ss, GrothendieckRing.of_iso sd]

include ss in
/-- There is no nontrivial invariant subset of the module simples under a
self-dual simple generator if the entire action is indecomposable. -/
theorem IsTensorGenerator.action_connected {X : C} [Simple X]
    (gen : IsTensorGenerator X) (sd : Xᘁ ≅ X)
    (irr : IsIndecomposableSemisimpleAction (C:=C) (M:=M)) (x : J) (P : J → Prop) (start : P x)
    (step : ∀ i j, P i → moduleActionMatrix k X j i ≠ 0 → P j) : ∀ y, P y := by
  let B := fusionBasedRingData (C:=C) k
  let Q := fusionCategorification (C:=C) k
  let F := (moduleActionRepresentation k ss).comp Q.ringEquiv.toRingHom
  have val (i : I) : F (B.basis i) = moduleActionMatrix k i.rep := by
    rw [show F (B.basis i) = moduleActionRepresentation k ss (Q.ringEquiv (B.basis i)) from rfl,
      Q.on_basis,moduleActionRepresentation_of]
    rfl
  have nn (i : I) (x y : J) : 0 ≤ F (B.basis i) y x := by rw [val]; exact Int.natCast_nonneg _
  have du (i : I) : F (B.basis (B.dual i)) = (F (B.basis i)).transpose := by
    have e : B.dual i = fusionDualClass k i := Q.indices_dual k i
    rw [val,val,e,← moduleActionMatrix_rightDual k ss,
      ← moduleActionRepresentation_of k ss,← moduleActionRepresentation_of k ss,
      GrothendieckRing.of_iso (fusionDualClassRepIso k i)]
  have base : ∀ i ∈ ({SimpleClass.of X} : Set I), ∀ x y, F (B.basis i) y x ≠ 0 → (P x ↔ P y) := by
    rintro i (rfl : i = SimpleClass.of X) u v
    rw [val,← moduleActionRepresentation_of k ss,
      GrothendieckRing.of_iso (SimpleClass.repOfIso X),moduleActionRepresentation_of]
    intro e
    exact ⟨fun pu => step u v pu e,fun pv => step v u pv
      ((moduleActionMatrix_symm k ss sd).apply v u |>.trans_ne e)⟩
  let := Q.actionOnSimples k ss
  intro y
  obtain ⟨i,ne⟩ := (Q.positiveActionBasis k ss).exists_action_coeff
    ((Q.irreducible_iff k ss).mpr irr) x y
  have nz : F (B.basis i) y x ≠ 0 := by
    rw [val]
    exact (Q.actionOnSimples_entry k ss i x y).symm.trans_ne ne
  have all := (tensorGenerates_iff_generated k _).mp ((isTensorGenerator_iff_singleton k X).mp gen)
  exact (B.generated_respects_partition F nn du P base (all i) x y nz).mp start

end CatLib
