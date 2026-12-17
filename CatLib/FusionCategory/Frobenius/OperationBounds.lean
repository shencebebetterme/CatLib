/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:31:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordOperations
public import CatLib.FusionCategory.Frobenius.TreeTransition

/-! # Integral word tensors give the stage estimates -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory Semisimple FusionCenter Module Reynolds
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] {I S : Type} {L : I → C}
    {k : Type} [Field k] [IsAlgClosed k] [FusionCategory k C]
    {d : FusionTree I × FusionTree I → ℕ} (base : Lattice k L d)
    (p : PivotalStructure C) (δ : k)
    (ar : S → Arrow L) (w : AbsoluteValue k ℝ≥0) (hw : IsNonarchimedean w)
    (g : GroupTuple d k) (x y z t : FusionTree I)

theorem id_le (h : (operations base p δ ar (.id x)).Integral w g) :
    (base.move g).sizes w x x (𝟙 _) ≤ 1 := by
  rw [operations,PackedBlock.integral] at h
  exact (size_le_iff w _ _).mpr fun i => h i ()

include hw in
theorem comp_le (h : (operations base p δ ar (.comp x y z)).Integral w g) (f e) :
    (base.move g).sizes w x z (f ≫ e) ≤
      (base.move g).sizes w x y f * (base.move g).sizes w y z e := by
  rw [operations,PackedBlock.integral] at h
  exact basisSize.bilinear w hw (base.move g x y) (base.move g y z) (base.move g x z)
    (Linear.comp (S := k) _ _ _) (fun i j => (size_le_iff w _ _).mpr fun l => h l (i,j)) f e

include hw in
theorem tensor_le (h : (operations base p δ ar (.tensor x y z t)).Integral w g) (f e) :
    (base.move g).sizes w (node x z) (node y t) (f ⊗ₘ e) ≤
      (base.move g).sizes w x y f * (base.move g).sizes w z t e := by
  rw [operations,PackedBlock.integral] at h
  exact basisSize.bilinear w hw (base.move g x y) (base.move g z t)
    (base.move g (node x z) (node y t)) (tensorHomLinear₂ k _ _ _ _)
    (fun i j => (size_le_iff w _ _).mpr fun l => h l (i,j)) f e

include hw in
theorem trace_le (h : (operations base p δ ar (.trace x y)).Integral w g) (f e) :
    w (comparisonTrace k p.iso (x.obj L) (f ≫ e)) ≤
      (base.move g).sizes w x y f * (base.move g).sizes w y x e := by
  rw [operations,PackedBlock.integral] at h
  exact pairing_le w hw (base.move g x y) (base.move g y x)
    ((Linear.comp (S := k) _ _ _).compr₂ (comparisonTrace k p.iso (x.obj L)))
    (fun i j => h () (i,j)) f e

theorem inverse_le (h : (operations base p δ ar (.inverse x y)).Integral w g) :
    basisSize w ((base.move g x y).tensorProduct (base.move g y x))
      (δ • inversePairing p (base.move g x y)) ≤ 1 := by
  rw [operations,PackedBlock.integral] at h
  rw [inversePairing_independent p (base x y) (base.move g x y)]
  exact (size_le_iff w _ _).mpr fun i => h i ()

theorem fixed_le (s : S) (h : (operations base p δ ar (.fixed s)).Integral w g) :
    (base.move g).sizes w (ar s).src (ar s).tgt (ar s).hom ≤ 1 := by
  rw [operations,PackedBlock.integral] at h
  exact (size_le_iff w _ _).mpr fun i => h i ()

open Filter
variable (u : ℕ → GroupTuple d k)
    (hu : ∀ a, ∀ᶠ n in atTop, (operations base p δ ar a).Integral w (u n))

include hu hw in
theorem stage_ops : StageBounds (fun n => (base.move (u n)).sizes w) where
  id x := (hu (.id x)).mono fun _ h => id_le base p δ ar w _ x h
  comp x y z := (hu (.comp x y z)).mono fun _ h => comp_le base p δ ar w hw _ x y z h
  tensor x y z t := (hu (.tensor x y z t)).mono fun _ h => tensor_le base p δ ar w hw _ x y z t h

include hu hw in
theorem stage_trace : TraceBound p w (fun n => base.move (u n)) :=
  fun x y => (hu (.trace x y)).mono fun _ h => trace_le base p δ ar w hw _ x y h

include hu in
theorem stage_fixed (s : S) :
    Bounded (fun n => (base.move (u n)).sizes w) (ar s).src (ar s).tgt (fun _ => (ar s).hom) :=
  ⟨1, (hu (.fixed s)).mono fun _ h => fixed_le base p δ ar w _ s h⟩

end CatLib.Frobenius.FusionTree
