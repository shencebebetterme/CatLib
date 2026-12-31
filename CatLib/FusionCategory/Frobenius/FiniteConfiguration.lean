/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:19:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InteriorInertia

/-! # Presentations of finite quotients of the configuration group -/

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

structure Presentation (hn : (n:AlgebraicClosure l) ≠ 0) (π : A.degree.ker →* Q) (m : ℕ)
    (T : Set P.S) (y : Form n → Kˣ) (L : IntermediateField (AlgebraicClosure l) K) : Prop where
  detects : Detects π T
  bounded : Bounded (divisor w l) Y.perm.ker m π
  pos : 0 < m
  primeTo : (m:K) ≠ 0
  root : ∀ d, y d ^ m = units (M.independent Y) hn d
  generated : L = (adjoin (M.field Y hn) (M.gens T y)).restrictScalars 𝕜

namespace Presentation

variable {M Y hn} (d : M.Presentation Y hn π m T y L)
include d

theorem sub : M.field Y hn ≤ L := by
  rw [d.generated]
  intro z hz
  exact (adjoin _ _).algebraMap_mem (⟨z,hz⟩ : M.field Y hn)

theorem mem (b) : (y b).val ∈ L := by
  rw [d.generated]
  exact subset_adjoin (M.field Y hn) (M.gens T y) (.inr (mem_range_self (f := values y) b))

theorem functions {s : P.S} (u : s ∈ T) : M.j s ∈ L := by
  rw [d.generated]
  exact subset_adjoin (M.field Y hn) (M.gens T y) (.inl ⟨_,u,rfl⟩)

theorem through : Through L (π.comp (M.deck Y)) :=
  M.through Y d.detects (fun _ h => d.functions h)

theorem invariant : Invariant (M.x Y) (colorPerm w) L := by
  rw [d.generated]
  exact field_stable (M.field Y hn) (M.permutes Y hn) (M.moves Y hn d.detects d.pos d.root)

theorem unram [IsAlgClosed K] :
    Diagonal.Unramified (M.independent Y) hn L (π.comp (M.deck Y)) :=
  M.unram Y hn d.sub d.through d.bounded

def Free : Prop :=
  ∀ i, NoInertia (fieldOf 𝕜 (axes (flags (M.independent Y) hn) y i)) L
    (ring 𝕜 (weight (units (M.independent Y) hn)) i)

theorem layer (h : Free (M := M) (Y := Y) (hn := hn) (y := y) (L := L)) :
    Layer m (units (M.independent Y) hn) y L (flags (M.independent Y) hn) :=
  ⟨d.pos,⟨none,Units.ext rfl⟩,⟨_,M.independent Y⟩,d.root,d.mem,h⟩

end Presentation

theorem present [IsAlgClosed K] (b : Bounded (divisor w l) Y.perm.ker m π)
    (t : Detects π T) (pos : 0 < m) (ne : (m:K) ≠ 0) :
    ∃ (y : Form n → Kˣ) (L : IntermediateField (AlgebraicClosure l) K)
        (_ : Algebra (M.field Y hn) L) (_ : IsScalarTower (M.field Y hn) L K)
        (_ : FiniteDimensional (M.field Y hn) L) (_ : IsGalois (M.field Y hn) L),
      M.Presentation Y hn π m T y L := by
  let a := units (M.independent Y) hn
  have q (d) : ∃ z : Kˣ, z ^ m = a d := by
    obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq (a d).val pos
    have nz : z ≠ 0 := fun h => (a d).ne_zero (by rw [← e,h,zero_pow pos.ne'])
    exact ⟨Units.mk0 z nz,Units.ext (by rw [Units.val_pow_eq_pow_val]; exact e)⟩
  choose y pow using q
  let B := adjoin (M.field Y hn) (M.gens T y)
  obtain ⟨fin,gal⟩ := M.galois Y hn t pos ne pow
  refine ⟨y,B.restrictScalars 𝕜,show Algebra (M.field Y hn) B from inferInstance,?_,
    fin,gal,t,b,pos,ne,pow,rfl⟩
  exact (show IsScalarTower (M.field Y hn) B K from
    IsScalarTower.of_algebraMap_eq fun _ => rfl)

end Frame
end Detectors

end CatLib.Frobenius.External.Companion.Specialization
