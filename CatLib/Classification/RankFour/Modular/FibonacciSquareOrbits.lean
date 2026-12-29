/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:21:31 +08:00
-/
module

public import CatLib.Classification.Modular.GaloisEntry
public import CatLib.Classification.RankFour.FibonacciSquareClasses
public import CatLib.NumberTheory.FifthRootPairs

/-! # Conjugate Fibonacci squares

Both the braided quotient and the ribbon quotient have ten classes.
The two simple generators may be exchanged. The same field
automorphism acts on their fifth roots, so that equality, inverse
pairing and the remaining pairs give three distinct orbits.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.Square
open CategoryTheory FusionTable RibbonRealization RankFour FifthRootPairs
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000

local notation "H" => Model.fibonacciSquared.table_laws

theorem ribbonInvariant_conjugate (P : RibbonModel) (σ : ℂ ≃+* ℂ) :
    ribbonInvariant (P.conjugate σ) = Sym2.map (conjugate σ) (ribbonInvariant P) := by
  exact congrArg₂ Sym2.mk (Subtype.ext (P.conjugate_twistScalar σ 1))
    (Subtype.ext (P.conjugate_twistScalar σ 2))

/-- Equal for the diagonal pair, reciprocal for the opposite pair,
and the third kind for an unmatched pair of orientations. -/
theorem orbit_iff (P Q : RibbonModel) :
    (∃ σ, P.ribbon.EquivalentOver ℂ (Q.conjugate σ).ribbon) ↔
      kind (ribbonInvariant P) = kind (ribbonInvariant Q) := by
  rw [← related_iff]
  apply exists_congr
  intro σ
  exact (ribbon_classification.equiv_iff P (Q.conjugate σ)).trans
    (by rw [ribbonInvariant_conjugate])

def modularParameters : Quotient (modularSetoid.{1,0} H) ≃ Sym2 Twist :=
  (modularClassesEquiv H modular).trans ribbonClasses

theorem ribbon_orbit_iff (x y : Quotient (modularSetoid.{1,0} H)) :
    RibbonOrbit H x y ↔ kind (modularParameters x) = kind (modularParameters y) := by
  induction x, y using Quotient.inductionOn₂ with
  | _ P Q => exact (ribbonOrbit_mk P Q).trans (orbit_iff P.val Q.val)

theorem forget_iff (P Q : RibbonRealization.Modular.{1,0} H) :
    (underlyingBraidedSetoid H).r P Q ↔ (modularSetoid H).r P Q := by
  refine (braided_classification.equiv_iff P.val.toBraidedRealization
    Q.val.toBraidedRealization).trans (Iff.trans ?_
      (ribbon_classification.equiv_iff P.val Q.val).symm)
  rw [braidedInvariant_forget,braidedInvariant_forget]

def uniqueLift : Quotient (underlyingBraidedSetoid.{1,0} H) ≃ Quotient (modularSetoid H) :=
  Quotient.congr (Equiv.refl _) forget_iff

theorem braided_orbit_iff (x y : Quotient (underlyingBraidedSetoid.{1,0} H)) :
    BraidedOrbit H x y ↔ RibbonOrbit H (uniqueLift x) (uniqueLift y) := by
  induction x, y using Quotient.inductionOn₂ with
  | _ P Q =>
    exact (braidedOrbit_mk P Q).trans ((exists_congr fun σ => forget_iff P (Q.conjugate σ)).trans
      (ribbonOrbit_mk P Q).symm)

theorem orbits : LowRankModular.EntryOrbits (.ofLaws H) {4,2,4} {4,2,4} := by
  have h : OrbitSizes (RibbonOrbit.{1,0} H) {4,2,4} := by
    apply OrbitSizes.congr modularParameters _ FifthRootPairs.orbit_sizes
    intro x y
    rw [ribbon_orbit_iff,related_iff]
  exact ⟨OrbitSizes.congr uniqueLift braided_orbit_iff h,h⟩

end CatLib.Fibonacci.Square
