/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:19:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecialFiber
public import CatLib.FusionCategory.Frobenius.DeckProjection

/-! # Extending the separable normalization to the algebraic closure -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Detectors

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension Mixed
variable {S L K E : Type} [CommRing S] [Field L] [Field K] [Field E] {p : ℕ} {j : S →+* K}

/-- The full algebraic closure differs from the separable one only
by purely inseparable elements. Record denominators before and
after imposing integrality. -/
structure PureExtension (j : S →+* K) (p : ℕ) : Prop where
  inj : Injective j
  integral : ∀ x : K, j.IsIntegralElem x → ∃ n : ℕ, ∃ s, j s = x ^ p ^ n
  clear : ∀ x : K, ∃ n : ℕ, ∃ s t, j t ≠ 0 ∧ j s / j t = x ^ p ^ n

theorem pure_extension [IsDomain S] [IsIntegrallyClosed S] [Algebra S L] [IsFractionRing S L]
    [ExpChar L p] [IsSepClosed L] (inj : Injective j)
    (alg : let _ := (IsFractionRing.lift (K := L) inj).toAlgebra
      Algebra.IsAlgebraic L K) : PureExtension j p := by
  let r : L →+* K := IsFractionRing.lift inj
  let _ := r.toAlgebra
  let _ := j.toAlgebra
  have eq (s : S) : r (algebraMap S L s) = j s := IsFractionRing.lift_algebraMap inj s
  have : IsScalarTower S L K := IsScalarTower.of_algebraMap_eq (fun s => (eq s).symm)
  have : Algebra.IsAlgebraic L K := alg
  refine ⟨inj,fun x m => ?_,fun x => ?_⟩
  · obtain ⟨n,a,h⟩ := IsPurelyInseparable.pow_mem L p x
    have i := (show IsIntegral S x from m).pow (p^n)
    rw [← h] at i
    obtain ⟨s,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (IsIntegral.tower_bot (algebraMap L K).injective i)
    exact ⟨n,s,(eq s).symm.trans h⟩
  obtain ⟨n,a,h⟩ := IsPurelyInseparable.pow_mem L p x
  obtain ⟨s,t,u,rfl⟩ := IsFractionRing.div_surjective S a
  refine ⟨n,s,t,(map_ne_zero_iff _ inj).mpr (nonZeroDivisors.ne_zero u),?_⟩
  rw [← eq,← eq,← map_div₀]
  exact h

variable {R : Type} [CommRing R] [IsDomain R]

theorem fractions : IsFractionRing (LiftRing R) (Sep R) := by
  have : Algebra.IsAlgebraic R (Sep R) :=
    IsFractionRing.comap_isAlgebraic_iff (K := FractionRing R) |>.mpr inferInstance
  exact integralClosure.isFractionRing_of_algebraic (fun _ e =>
    (map_eq_zero_iff _ (lift_injective R)).mp (Subtype.ext e))

open ColoredCoordinates ColoredBraid Arrangement Arrangement.Diagonal MvPolynomial
variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l : Type} [Field l] [Finite l]
    [Algebra (AlgebraicClosure l) K]

local notation "𝕜" => AlgebraicClosure l

variable {A : Constants (generic (Base w l)) l}
    (M : Frame A K) (Y : RootFrame (generic (Base w l)))

include Y in
theorem Frame.pure [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP l p] :
    PureExtension M.j p := by
  let B := Base w l
  have : IsFractionRing (LiftRing B) (Sep B) := fractions
  have : IsIntegrallyClosed (LiftRing B) :=
    (IsIntegrallyClosed.integralClosure_eq_bot_iff (Sep B)).mp integralClosure_idem
  have cp : CharP (Sep B) p := charP_of_injective_ringHom
    (f := (algebraMap (LiftRing B) (Sep B)).comp ((algebraMap B (LiftRing B)).comp C))
    ((IsFractionRing.injective (LiftRing B) (Sep B)).comp
      ((lift_injective B).comp (MvPolynomial.C_injective _ _))) p
  let j : LiftRing B →+* K := M.j
  have i : Injective j := M.inj
  change PureExtension j p
  apply pure_extension (L := Sep B) i
  let q : Sep B →+* K := IsFractionRing.lift i
  let a := (algebraMap (LiftRing B) (Sep B)).comp A.i
  have c (b) : q (a b) = algebraMap 𝕜 K b :=
    (IsFractionRing.lift_algebraMap i _).trans (M.constant b)
  have v (u) : M.x Y u ∈ q.fieldRange := ⟨_,IsFractionRing.lift_algebraMap i (Y.root u)⟩
  let F := fixedField 𝕜 (M.x Y)
  have : Algebra.IsAlgebraic F K := (M.above _ (M.base_subring Y F.algebraMap_mem
    (fun u => IntermediateField.subset_adjoin 𝕜 _ (mem_range_self u)))).1
  let _ := q.toAlgebra
  have := algebraic_embedding q a c v
  exact IsAlgClosure.isAlgebraic

end Detectors

end CatLib.Frobenius.External.Companion.Specialization
