/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:15:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AlgebraicFrobenius
public import Mathlib.FieldTheory.Finite.GaloisField

/-! # The residue field of the place and the geometric constants -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}


namespace Rational

variable {p : ℕ} [Fact p.Prime]

theorem prime_closure (A L : Type) [Field A] [Finite A] [Field L] [Algebra A L]
    [Algebra (ZMod p) A] [Algebra (ZMod p) L] [IsAlgClosed L] [Algebra.IsAlgebraic A L] :
    IsAlgClosure (ZMod p) L := by
  have : IsScalarTower (ZMod p) A L :=
    IsScalarTower.of_algebraMap_eq fun x =>
      DFunLike.congr_fun (Subsingleton.elim (algebraMap (ZMod p) L)
        ((algebraMap A L).comp (algebraMap (ZMod p) A))) x
  have : Algebra.IsAlgebraic (ZMod p) A := Algebra.IsAlgebraic.of_finite _ _
  exact ⟨inferInstance,Algebra.IsAlgebraic.trans _ A _⟩

theorem special_residue [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k]
    (V : ValuationSubring k) [CharP (ResidueField V) p]
    (A : Type) [Field A] [Finite A] [CharP A p] :
    Nonempty (ResidueField V ≃+* const A) := by
  let _ := ZMod.algebra A p
  let _ := ZMod.algebra (const A) p
  have := closed A
  have := prime_closure (p := p) A (const A)
  exact residue_equiv V p (const A)

theorem restrict_pow (R : Type) [Field R] [Algebra R k] (σ : Gal(k/R)) (n : ℕ) :
    (σ^n).toRingEquiv = (σ.toRingEquiv : RingAut k)^n :=
  map_pow (MonoidHom.mk' (fun a : Gal(k/R) => (a.toRingEquiv : RingAut k)) (fun _ _ => rfl)) σ n

end Rational

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
