/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:03:20 +08:00
-/
module

public import CatLib.Modular.WZW.ClosedSemisimple

/-! # The Hopf pairing on simple type-one modules

A probe at the vacuum computes the pivotal dimension. Cyclicity of the
trace compares two eigenvalues even when one simple lies on the affine
wall. Neither the Weyl character formula nor a ribbon structure on a
zero-dimensional simple is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory QuantumGroup.Lusztig MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {t : DynkinType} {k : ℕ}

theorem probeValue_zero_sum (X : t.TypeOneModules k) [Fintype X.obj.Index] :
    t.probeValue k X 0 = ∑ i, t.pivotPhase k (X.obj.p.degree i) := by
  rw [t.probeValue_eq]
  simp only [probePhase, show t.shiftWeight 0 = t.weylVector from Weight.shifted_vacuum t k]
  rfl

theorem probeValue_zero (X : t.TypeOneModules k) :
    t.probeValue k X 0 = ((t.typeOnePivotal k).dim X).asHom.hom.val.hom.hom (1 : ℂ) := by
  let := X.obj.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ X.obj.obj.V)
  change _ = ((t.typeOnePivotal k).leftTrace (𝟙 X)).hom.val.hom.hom (1 : ℂ)
  rw [typeOneTrace, probeValue_zero_sum]
  exact (t.weightPivotalDim k X.obj).symm

namespace LongestAction
variable (h : t.LongestAction k) {X Y : t.TypeOneModules k}

theorem probe_trace {c : ℂ} (e : (h.loop Y).app X = c • 𝟙 X) :
    ((t.weightPivotal k).leftTrace
      ((h.crossing X Y).hom.hom ≫ (h.crossing Y X).hom.hom)).val.hom.hom (1 : ℂ) =
      t.probeValue k X 0 * c := by
  let := X.obj.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ X.obj.obj.V)
  rw [probeValue_zero_sum]
  exact trace_of_partial_scalar (X := X.obj) (Y := Y.obj) _ c (congrArg (fun f => f.hom) e)

theorem probe_pairing {c d : ℂ} (e : (h.loop Y).app X = c • 𝟙 X)
    (f : (h.loop X).app Y = d • 𝟙 Y) :
    t.probeValue k X 0 * c = t.probeValue k Y 0 * d := by
  rw [← h.probe_trace e, ← h.probe_trace f]
  let p := t.weightPivotal k
  have et (U V : t.WeightModules k) (a : U ⟶ V) (b : V ⟶ U) :
      leftQuantumTrace ((a ≫ b) ≫ p.iso.hom.app U) =
      leftQuantumTrace ((b ≫ a) ≫ p.iso.hom.app V) := by
    rw [Category.assoc, leftQuantumTrace_cyclic, Category.assoc,
      ← p.iso.hom.naturality, Category.assoc]
    rfl
  have he : p.leftTrace ((h.crossing X Y).hom.hom ≫ (h.crossing Y X).hom.hom) =
      p.leftTrace ((h.crossing Y X).hom.hom ≫ (h.crossing X Y).hom.hom) :=
    congrArg End.asHom (et _ _ _ _)
  rw [show t.weightPivotal k = p from rfl, he]

end LongestAction

variable (hk : 1 ≤ k) (a : Weight t (k+1)) (b : Weight t k)

theorem closed_pairing :
    t.probeValue k (a.closedModule hk) 0 * t.probeValue k b.integrableModule a.val =
    t.probeValue k b.integrableModule 0 * t.probeValue k (a.closedModule hk) b.val := by
  let h := t.longestAction k
  let : Simple b.integrableModule.obj := inferInstanceAs (Simple b.alcoveModule)
  exact h.probe_pairing (h.loop_closed hk a b.integrableModule)
    (h.loop_top (a.closedModule hk) b.val b.alcoveVector_highest.proj
      b.alcoveVector_highest.ne_zero
      (b.basis_height_le b.coord_factorial_ne_zero b.alcoveVector_highest))

/-- A scalar comparison with a single interior probe detects vanishing. -/
theorem closed_dim_zero_of_probe {z : ℂ}
    (rot : t.probeValue k (a.closedModule hk) b.val = z * t.probeValue k (a.closedModule hk) 0)
    (ne : t.probeValue k b.integrableModule a.val ≠ t.probeValue k b.integrableModule 0 * z) :
    ((t.typeOnePivotal k).dim (a.closedModule hk)).asHom.hom.val.hom.hom (1 : ℂ) = 0 := by
  rw [← probeValue_zero]
  have e := closed_pairing hk a b
  rw [rot, ← mul_assoc, mul_comm _ (t.probeValue k (a.closedModule hk) 0)] at e
  by_contra hn
  exact ne (mul_left_cancel₀ hn e)

end CatLib.WZW.DynkinType
