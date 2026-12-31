/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:31:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PermuteCharts

/-! # Permuting the lifted rooted charts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

open IntermediateField CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
attribute [local instance] witt_zero

variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Fintype E] {n m p : ℕ}
    [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p]
    {a y : E → Kˣ} {L : IntermediateField k K}
    {f : ∀ i, Flag k (values a) i n} {c Y : E → (W p K)ˣ}

def autos (k K : Type) [Field k] [Field K] [Algebra k K] : Gal(K/k) →* RingAut K :=
  MulSemiringAction.toRingAut _ _

abbrev move (p : ℕ) [Fact p.Prime] (g : Gal(K/k)) :=
  lift p (autos k K) g

namespace Layer

variable [Algebra.IsAlgebraic (fieldOf k a) K]
    [Algebra (fieldOf k a) L] [IsScalarTower (fieldOf k a) L K]
    [FiniteDimensional (fieldOf k a) L] [IsGalois (fieldOf k a) L]
    [IsAlgClosed K] (A : Layer m a y L f) (B : LiftData k m a y c Y)
variable [IsAlgClosed k]

omit [IsAlgClosed k] in
theorem ratio_regular (i : Choice E) (b d : E)
    (h : constantCoeff (Y b / Y d).val ∈ charts (weight a) L i) :
    (Y b / Y d).val ∈ ((A.lift_frames B).atlas.chart i).regular := by
  let F := A.lift_frames B
  let T := F.atlas.chart i
  have sc (z) : embed p k K z ∈ T.regular := T.constants _ (fun t => A.base i
    ((affine k (values (weight a)) i).algebraMap_mem (constantCoeff t))) Witt.split z
  have co (j) : ((f i).coord Y j).val ∈ T.regular := lifted F.red (F.chart i) j
  have reg : regular c i ((charts (weight a) L i).comap constantCoeff) := by
    intro s u t
    apply (Subring.mem_comap).mpr
    rw [B.value]
    exact A.ratios i s u t
  have unroot (v w) : constantCoeff (c v / c w).val ∈ charts (weight a) L i →
      constantCoeff (Y v / Y w).val ∈ charts (weight a) L i := by
    rw [B.value,B.valueRoot]
    exact A.unroot i v w
  rcases (f i).lift_compare B.compat B.root T reg sc co B.tame unroot b d with l|l
  · exact l
  have t := T.invert l (by rw [residue_inv,inv_inv]; exact h)
  rwa [inv_inv] at t

variable {s : Equiv.Perm E} (g : Gal(K/k))
    (perm : ∀ d, move p g (c d).val = (c (s d)).val)
    (st : ∀ z ∈ L, g z ∈ L)

include perm st

theorem change_chart :
    (A.lift_frames B).Map (A.lift_frames B) (move p g).toRingHom (choices s) := by
  have move_a (d) : g (a d).val = (a (s d)).val := by
    rw [← B.red]
    exact congrArg constantCoeff (perm d)
  refine ⟨map_weight _ perm,fun i x t => chart_maps g move_a st i t,?_⟩
  intro i j
  let b := (f i).pivot j.castSucc
  let d := (f i).pivot j.succ
  let u := Y (s b) / Y (s d)
  let v := Units.map (move p g).toMonoidHom (axes f Y i j)
  have power : v.val ^ m = u.val ^ m := by
    change (move p g (Y b / Y d).val)^m = _
    rw [← map_pow,ratio_power B.root]
    exact (map_ratio (move p g).toRingHom perm b d).trans (ratio_power B.root _ _).symm
  have t : constantCoeff v.val ∈ charts (weight a) L (choices s i) :=
    chart_maps g move_a st i ((A.lift_frames B).chart i |>.mem j)
  let _ : NeZero (m:K) := ⟨B.tame⟩
  refine ((A.lift_frames B).atlas.chart _).torsion (m := m)
    ((A.symmetries B).roots _) v u (A.ratio_regular B _ _ _ ?_) power
  apply norm_root A.pos
  · rw [B.valueRoot,Units.val_div_eq_div_val]
    exact L.div_mem (A.mem _) (A.mem _)
  change constantCoeff u.val ^ m ∈ _
  rw [← map_pow,← power,map_pow]
  exact Subring.pow_mem _ t _

theorem move_open : (A.lift_frames B).atlas.openRing ≤
    (A.lift_frames B).atlas.openRing.comap (move p g).toRingHom :=
  iSup_le fun i _ h => (A.lift_frames B).atlas.local_le _ ((A.change_chart B g perm st).local_map i h)

end Layer

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
