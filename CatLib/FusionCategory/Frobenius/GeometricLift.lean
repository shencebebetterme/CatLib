/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:39:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RelativeConstants
public import CatLib.FusionCategory.Frobenius.AlgebraicScalars
public import CatLib.FusionCategory.Frobenius.WittAtlas

/-! # Geometric integrality of the generic fiber of a Witt lift -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped TensorProduct

theorem Constants.Compatible.generic {B R k K S C : Type} [CommRing B] [CommRing R]
    [Field k] [Field K] [Algebra k K] [CommRing S] [Field C] [IsDomain B]
    [IsDomain R] [IsIntegrallyClosed R] [CharZero R] [Nonempty (NormalizedGCDMonoid B)]
    [Algebra B R] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] {s : B →+* k} {r : R →+* K}
    [IsAdicComplete (Ideal.span {(p:B)}) B] [IsAdicComplete (Ideal.span {(p:R)}) R]
    [Algebra B S] [Algebra B C] [Algebra (FractionRing B) C]
    [IsScalarTower B (FractionRing B) C] [IsAlgClosure (FractionRing B) C]
    (c : Constants.Compatible p s r) (j : S →+* R) (hj : Injective j)
    (comm : ∀ b, j (algebraMap B S b) = algebraMap B R b) : IsDomain (C ⊗[B] S) := by
  let L := FractionRing R
  have ct : IsScalarTower B R L := inferInstance
  have : FaithfulSMul B L := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (by rw [IsScalarTower.algebraMap_eq B R L]; exact (IsFractionRing.injective R L).comp c.inj)
  let _ := FractionRing.liftAlgebra B L
  have rel := Constants.field (L := L) (F := FractionRing B) (fun x : R => c.ring (x := x))
  refine Scalars.domain C rel ((algebraMap R L).comp j)
    ((IsFractionRing.injective R L).comp hj) (fun b => ?_)
  rw [RingHom.comp_apply,comm,← IsScalarTower.algebraMap_apply B R L,
    ← IsScalarTower.algebraMap_apply B (FractionRing B) L]

namespace Witt
open WittVector

/-- Every subring of the ambient Witt ring containing the constant lifts stays a domain
after extension to an algebraic closure of the fraction field of the constants. -/
theorem geometric {p : ℕ} [Fact p.Prime] {k K C S : Type} [Field k] [Field K]
    [Field C] [CommRing S] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p]
    [IsAlgClosed k] [Algebra k K] [Algebra (W p k) S] [Algebra (W p k) C]
    [Algebra (FractionRing (W p k)) C] [IsScalarTower (W p k) (FractionRing (W p k)) C]
    [IsAlgClosure (FractionRing (W p k)) C]
    (j : S →+* W p K) (inj : Injective j)
    (comm : ∀ b, j (algebraMap (W p k) S b) = embed p k K b) :
    IsDomain (C ⊗[W p k] S) := by
  let _ := (embed p k K).toAlgebra
  let _ : CharZero (W p K) := witt_zero
  have c : Constants.Compatible p (constantCoeff (R := k)) (constantCoeff (R := K)) :=
    ⟨witt,witt,(irreducible p).not_isUnit,WittVector.map_injective _ (algebraMap k K).injective,
      fun _ => rfl⟩
  exact c.generic j inj comm

end Witt

end CatLib.Frobenius.External.Companion.Specialization
