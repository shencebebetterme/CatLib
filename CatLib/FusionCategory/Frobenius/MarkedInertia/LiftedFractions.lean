/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:41:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.PointConjugacy

/-! # Roots of arbitrary ratios on the lifted open
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IntermediateField CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
attribute [local instance] witt_zero

variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Fintype E] {n m p : ℕ}
    [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p]
    {a y : E → Kˣ} {L : IntermediateField k K}
    {f : ∀ i, Flag k (values a) i n} {c Y : E → (W p K)ˣ}

namespace Layer

variable [Algebra.IsAlgebraic (fieldOf k a) K]
    [Algebra (fieldOf k a) L] [IsScalarTower (fieldOf k a) L K]
    [FiniteDimensional (fieldOf k a) L] [IsGalois (fieldOf k a) L]
    [IsAlgClosed K] (A : Layer m a y L f) (B : LiftData k m a y c Y)

theorem regular_compare (i : Choice E) (d b : E) :
    (Y d / Y b).val ∈ ((A.lift_frames B).atlas.chart i).regular ∨
    ((Y d / Y b)⁻¹).val ∈ ((A.lift_frames B).atlas.chart i).regular := by
  let T := A.lift_frames B
  let r := constantCoeff (p := p) (R := K)
  have reg : regular c i ((charts (weight a) L i).comap r) := by
    intro s d hd
    apply (Subring.mem_comap).mpr
    rw [show r = constantCoeff from rfl,B.value]
    exact A.ratios i s d hd
  exact (f i).lift_compare B.compat B.root (T.atlas.chart i) reg
    ((T.atlas.chart i).constants (embed p k K) (fun b =>
      A.base i ((affine k (values (weight a)) i).algebraMap_mem (constantCoeff b))) Witt.split)
    (lifted T.red (T.chart i)) B.tame (by
      intro b d
      rw [B.value,B.valueRoot]
      exact A.unroot i b d) d b

theorem total_root (d b : E) : (Y d / Y b).val ∈ A.total B := by
  let s : Block E := ⟨{d,b},by simp⟩
  let i := update (anyChoice E) s ⟨d,by simp [s]⟩
  have t := chart c (embed p k K) i s b (by simp [s])
  simp only [i,update_self] at t
  apply (A.lift_frames B).atlas.local_le i
  apply (A.lift_frames B).atlas.root i (Y d / Y b) A.pos _ (fun j => A.regular_compare B j d b)
  rw [ratio_power B.root]
  exact (A.lift_base B).le_local i t

end Layer

end CatLib.Frobenius.External.Companion.Specialization.Arrangement
