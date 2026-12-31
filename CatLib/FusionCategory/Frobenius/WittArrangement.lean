/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:21:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TameLayers
public import CatLib.FusionCategory.Frobenius.WittAtlas
public import CatLib.FusionCategory.Frobenius.FreeOpen

/-! # Tame Galois layers in Witt coordinates -/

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

/-- Lift the relations between the arrangement forms, together with roots. -/
structure LiftData (k : Type) [Field k] [Algebra k K] (m : ℕ) (a y : E → Kˣ)
    (c Y : E → (W p K)ˣ) : Prop where
  tame : (m:K) ≠ 0
  red : reduce constantCoeff c = a
  redRoot : reduce constantCoeff Y = y
  compat : Compatible k (values a) (embed p k K) c
  root : ∀ d, Y d ^ m = c d
  fixed : ∀ d, (c d).val ∈ invariants (lift p (action (fieldOf k a)))

namespace LiftData

variable (B : LiftData k m a y c Y)

include B

omit [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p] in
theorem weights_fixed (i) : (weight c i).val ∈ invariants (lift p (action (fieldOf k a))) := by
  apply inv_unit
  rw [Units.coe_prod]
  exact Subring.prod_mem _ fun d _ => B.fixed (i d).val

omit [Fintype E] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p] in
theorem powers (g : ∀ i, Flag k (values a) i n) (i j) :
    (axes g Y i j).val ^ m ∈ invariants (lift p (action (fieldOf k a))) := by
  rw [axes,Flag.coord,ratio_power B.root,div_eq_mul_inv,Units.val_mul]
  exact Subring.mul_mem _ (B.fixed _) (inv_unit _ (B.fixed _))

omit [Fintype E] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p] in
theorem value (b d) : constantCoeff (c b / c d).val = (a b / a d).val := by
  rw [← B.red]
  exact congrArg Units.val (map_div (Units.map (constantCoeff (p := p) (R := K)).toMonoidHom) _ _)

omit [Fintype E] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p] in
theorem valueRoot (b d) : constantCoeff (Y b / Y d).val = (y b / y d).val := by
  rw [← B.redRoot]
  exact congrArg Units.val (map_div (Units.map (constantCoeff (p := p) (R := K)).toMonoidHom) _ _)

end LiftData

namespace Layer

variable [Algebra.IsAlgebraic (fieldOf k a) K]
    [Algebra (fieldOf k a) L] [IsScalarTower (fieldOf k a) L K]
    [FiniteDimensional (fieldOf k a) L] [IsGalois (fieldOf k a) L]
    [IsAlgClosed K] (A : Layer m a y L f) (B : LiftData k m a y c Y)

include A B

theorem lift_frames :
    Frames p constantCoeff (weight c) (charts (weight a) L) (overlap (weight a) L)
      (axes f Y) := by
  apply frames f B.compat witt B.root B.tame _ _ _ Witt.split
  · intro i
    rw [axes_reduce,B.redRoot]
    exact A.coordinates i
  · intro i j
    rw [axes_reduce,B.redRoot]
    exact A.cross i j
  · exact fun _ _ => norm_le le_sup_left
  · exact fun _ _ => norm_le le_sup_right
  · intro i s d hd
    apply (Subring.mem_comap).mpr
    rw [B.value]
    exact A.ratios i s d hd
  · intro i b d
    rw [B.value,B.valueRoot]
    exact A.unroot i b d
  · intro i b
    exact A.base i ((affine k (values (weight a)) i).algebraMap_mem (constantCoeff b))

omit [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p] [IsAlgClosed K] in
theorem lift_cover : Cover k (weights constantCoeff (weight c))
    (charts (weight a) L) (overlap (weight a) L) := by
  rw [weight_reduce,B.red]
  exact A.cover

theorem lift_base :
    FixedBase k (A.lift_frames B).atlas (embed p k K)
      (invariants (lift p (action (fieldOf k a)))) := by
  apply Witt.base _ (A.lift_cover B) (fun d => fixes ((fieldOf k a).algebraMap_mem d))
    B.weights_fixed
  rw [weight_reduce,B.red]
  exact A.fixed

variable [IsAlgClosed k]

theorem symmetries :
    Symmetries m (A.lift_frames B) (lift p (action (fieldOf k a))) (action (fieldOf k a)) := by
  refine Witt.tame _ B.tame A.stable B.weights_fixed (B.powers f) ?_
  intro i x h
  have hx : IsIntegral k x := IsIntegral.of_pow A.pos (by rw [h]; exact isIntegral_one)
  obtain ⟨d,eq⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := integralClosure k K)).2 ⟨x,hx⟩
  rw [← show algebraMap k K d = x from congrArg Subtype.val eq]
  exact A.base i ((affine k (values (weight a)) i).algebraMap_mem d)

theorem free_lift : (A.symmetries B).Free := by
  intro i E _ _ g fix ψ h
  have eq : ∀ j, g (values (axes f y i) j) = values (axes f y i) j := by
    intro j
    specialize fix j
    change g ((constantCoeff ∘ values (axes f Y i)) j) = (constantCoeff ∘ values (axes f Y i)) j at fix
    rw [axes_reduce,B.redRoot] at fix
    exact fix
  obtain ⟨u,hu⟩ := extend_base g eq
  have key := A.free i E ψ u (by
    intro b d e
    rw [hu] at e
    rw [show d = ((A.symmetries B).stable i).action g b from Subtype.ext e.symm]
    exact (h b).symm)
  apply RingEquiv.ext
  intro b
  exact Subtype.ext ((hu b.val).symm.trans (key _ b.2.1))

end Layer

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
