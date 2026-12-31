/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:33:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineSpecialization

/-! # Simultaneous specialization of two group quotients -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.NormalExtension
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
open scoped nonZeroDivisors
variable {R A B U K L : Type} [CommRing R] [Group A] [Group B] [Group U]
    {P : NormalExtension R} {D E : R} {π : P.G →* A} {q : P.G →* B}

theorem Unramified.shrink (h : P.Unramified D π) (le : D ∣ E) :
    P.Unramified E π := by
  obtain ⟨a,rfl⟩ := le
  rintro g ⟨F,_,y,nz,e⟩
  rw [map_mul,map_mul] at nz
  exact h _ ⟨F,inferInstance,y,left_ne_zero_of_mul nz,e⟩

theorem Unramified.prod (h : P.Unramified D π) (u : P.Unramified D q) :
    P.Unramified D (π.prod q) :=
  fun g m => Prod.ext (h g m) (u g m)

variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace U]
    [Field K] [Field L] [Algebra K L] {x : R →+* K}

def Specialization.project (C : Specialization q x L) {j : B →* U}
    (c : Continuous j) : Specialization (j.comp q) x L where
  point := C.point
  above := C.above
  map := j.comp C.map
  cont := c.comp C.cont
  lift g := by
    obtain ⟨a,e,u⟩ := C.lift g
    exact ⟨a,congrArg j e,u⟩

def Specialization.pair (T : Specialization π x L) (C : Specialization q x L)
    (eq : T.point = C.point) (u : P.Unramified D π) (nz : x D ≠ 0) :
    Specialization (π.prod q) x L where
  point := C.point
  above := C.above
  map := T.map.prod C.map
  cont := T.cont.prodMk C.cont
  lift g := by
    obtain ⟨a,e,r⟩ := C.lift g
    obtain ⟨b,v,s⟩ := T.lift g
    refine ⟨a,Prod.ext (show π a = T.map g from Eq.trans ?_ v) e,r⟩
    apply u.eq (y := C.point)
    · rw [C.above]
      exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr nz
    intro z
    rw [r,← eq,s]

end CatLib.Frobenius.External.Companion.Affine.NormalExtension
