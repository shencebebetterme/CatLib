/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:14:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LayerGenerators
public import CatLib.FusionCategory.Frobenius.DiagonalQuotient

/-! # Fields cut out by a geometric quotient -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Detectors

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension
open ColoredCoordinates ColoredBraid Arrangement Arrangement.Diagonal MvPolynomial

variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l K : Type} [Field l] [Finite l] [Field K]
    [Algebra (AlgebraicClosure l) K] {P : NormalExtension (Base w l)} {A : Constants P l}

local notation "𝕜" => AlgebraicClosure l

namespace Frame

variable (M : Frame A K) (Y : RootFrame P)

open IntermediateField

variable (hn : (n:AlgebraicClosure l) ≠ 0) {Q : Type} [Group Q] {π : A.degree.ker →* Q}
    {T : Set P.S} {m : ℕ} {y : Form n → Kˣ}

variable {L : IntermediateField (AlgebraicClosure l) K}

theorem through (t : Detects π T) (mem : ∀ s ∈ T, M.j s ∈ L) :
    Through L (π.comp (M.deck Y)) := by
  intro g fixed
  exact (t.detects _).mpr fun s hs => M.inj ((M.acts Y g s).trans (fixed _ (mem s hs)))

theorem sep_fixed {k E : Type} [Field k] [Field E] [Algebra k E]
    [IsAlgClosed E] [Algebra.IsAlgebraic k E] {a : E} (sep : IsSeparable k a)
    (fixed : ∀ g : Gal(E/k), g a = a) : a ∈ range (algebraMap k E) := by
  have : IsAlgClosure k E := ⟨inferInstance,inferInstance⟩
  let F := separableClosure k E
  let b : F := ⟨a,mem_separableClosure_iff.mpr sep⟩
  have eq (g : Gal(F/k)) : g b = b := by
    obtain ⟨g,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := F) E g
    exact Subtype.ext ((g.restrictNormal_commutes F b).trans (fixed g))
  obtain ⟨x,h⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed b).mpr eq
  exact ⟨x,congrArg Subtype.val h⟩

variable [IsAlgClosed K]

theorem fixed_in (a : M.field Y hn ≤ L) (pass : Through L (π.comp (M.deck Y)))
    (s : P.S) (fix : ∀ g : π.ker, g.val.val • s = s) : M.j s ∈ L := by
  let _ := (IntermediateField.inclusion a).toRingHom.toAlgebra
  have : IsScalarTower (M.field Y hn) L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := M.algebraic Y hn
  have : Algebra.IsAlgebraic L K := Algebra.IsAlgebraic.tower_top (K := M.field Y hn) L
  have eq (g : Gal(K/L)) : g (M.j s) = M.j s := by
    let v := ordered (M.independent Y) hn (g.restrictScalars (M.field Y hn)) (colorPerm w)
    have kill : M.deck Y v ∈ π.ker := pass v (fun z hz => g.commutes (⟨z,hz⟩ : L))
    exact (M.acts Y v s).symm.trans (congrArg M.j (fix ⟨_,kill⟩))
  obtain ⟨z,e⟩ := sep_fixed ((M.separable Y hn s).tower_top L) eq
  exact e ▸ z.property

end Frame
end Detectors

end CatLib.Frobenius.External.Companion.Specialization
