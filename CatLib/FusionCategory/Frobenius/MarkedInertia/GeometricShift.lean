/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:05:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.TameDeck

/-! # Lifting prime Frobenius to the geometric closure
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open ColoredBraid Sphere ColoredCoordinates
open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l K : Type} [Field l] [Finite l] [Field K]
    [Algebra (AlgebraicClosure l) K] (M : Detectors.Frame (colorConstants w l) K)
    (Y : RootFrame (colorExtension w l))

local notation "𝕜" => AlgebraicClosure l

variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP l p]
    (T : PrimeAction (colorConstants w l) p)

include Y in
theorem geometric_shift :
    ∃ G : K ≃+* K, ∀ s, G (M.j s) = M.j (T.f s) := by
  let P := colorExtension w l
  let E := FractionRing P.S
  let q₁ : E →+* K := IsFractionRing.lift M.inj
  have inj : Injective (M.j.comp T.f) := M.inj.comp T.inj
  let q₂ : E →+* K := IsFractionRing.lift inj
  let a := (algebraMap P.S E).comp (colorConstants w l).i
  let e := frobeniusEquiv 𝕜 p
  have c₁ (b) : q₁ (a b) = algebraMap 𝕜 K b :=
    (IsFractionRing.lift_algebraMap M.inj _).trans (M.constant b)
  have c₂ (b) : q₂ ((a.comp e.symm.toRingHom) b) = algebraMap 𝕜 K b := by
    refine (IsFractionRing.lift_algebraMap inj _).trans ?_
    change M.j (T.f ((colorConstants w l).i (e.symm b))) = _
    rw [T.constant,show e.symm b ^ p = b from e.apply_symm_apply b,M.constant]
  obtain ⟨s,_,r⟩ := Y.on_roots T
  have v₁ (i) : M.x Y i ∈ q₁.fieldRange := ⟨_,IsFractionRing.lift_algebraMap M.inj (Y.root i)⟩
  have v₂ (i) : M.x Y i ∈ q₂.fieldRange := by
    refine ⟨_,(IsFractionRing.lift_algebraMap inj (Y.root (s.symm i))).trans ?_⟩
    rw [RingHom.comp_apply,← r,s.apply_symm_apply]
    rfl
  let F := Mixed.fixedField 𝕜 (M.x Y)
  have : Algebra.IsAlgebraic F K := (M.above _ (M.base_subring Y F.algebraMap_mem
    (fun u => IntermediateField.subset_adjoin 𝕜 _ (mem_range_self u)))).1
  have h₁ := Mixed.algebraic_embedding q₁ a c₁ v₁
  have h₂ := Mixed.algebraic_embedding q₂ _ c₂ v₂
  let G := @IsAlgClosure.equivOfEquiv E E K K _ _ _ _ q₂.toAlgebra _ h₂ q₁.toAlgebra _ h₁
    _ _ (.refl E)
  refine ⟨G,fun s => ?_⟩
  have q : G (q₁ (algebraMap P.S E s)) = q₂ (algebraMap P.S E s) :=
    @IsAlgClosure.equivOfEquiv_algebraMap E E K K _ _ _ _ q₂.toAlgebra _ h₂ q₁.toAlgebra _ h₁
      _ _ (.refl E) _
  exact (congrArg G (IsFractionRing.lift_algebraMap (K := E) M.inj s).symm).trans
    (q.trans (IsFractionRing.lift_algebraMap inj s))

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
