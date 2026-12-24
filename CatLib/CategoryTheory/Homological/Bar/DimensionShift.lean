/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:56:44 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Truncation

/-! # Dimension shifting is Yoneda multiplication

The isomorphism in positive degree comes directly from the identity
lift. A second resolution of the syzygy is allowed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} [U.PreservesEpimorphisms] [U.PreservesMonomorphisms]
  {P Q : Augmented C}

variable (k : Type*) [CommRing k] [Linear k C]
  (hP : P.Resolves U) (hQ : Q.Resolves U)
  {Y : C} {m n : ℕ}

variable (P) (m n : ℕ)

/-- The universal extension with values in the m-th syzygy. -/
def universal : (P.complex k (P.syzygy m)).homology m :=
  P.classOf k _ m ⟨P.project m, P.d_project m⟩

variable {P}

local notation "Uₘ" => universal P k m

theorem universal_classOf (f : (P.tail m).cocycles k Y n) :
    yoneda k hP (hP.tail m) (Uₘ) ((P.tail m).classOf k Y n f) =
      P.classOf k Y (m+n) ⟨f.val, f.property⟩ := by
  erw [universal, yoneda_classOf k hP (hP.tail m) _ f (P.tailLift m)]
  exact congrArg (P.classOf k _ _) (Subtype.ext (id_comp _))

theorem universal_surjective :
    Function.Surjective (yonedaLinear k hP (hP.tail m) Y m n (Uₘ)) := by
  intro x
  obtain ⟨f, rfl⟩ := P.classOf_surjective k Y (m+n) x
  exact ⟨_, universal_classOf k hP m n ⟨f.val, f.property⟩⟩

theorem universal_injective (hn : 0 < n) :
    Function.Injective (yonedaLinear k hP (hP.tail m) Y m n (Uₘ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨f, rfl⟩ := (P.tail m).classOf_surjective k Y (n+1) x
  erw [yonedaLinear_apply, universal_classOf, P.classOf_eq_zero, P.boundary_succ] at hx
  rw [classOf_eq_zero, boundary_succ]
  exact hx

def tailEquiv (Y : C) (hn : 0 < n) :
    ((P.tail m).complex k Y).homology n ≃ₗ[k] (P.complex k Y).homology (m+n) :=
  LinearEquiv.ofBijective _ ⟨universal_injective k hP m n hn, universal_surjective k hP m n⟩

/-- Resolve the syzygy in any convenient way. -/
def dimensionShift (e : P.syzygy m ≅ Q.obj 0) (Y : C) (hn : 0 < n) :
    (Q.complex k Y).homology n ≃ₗ[k] (P.complex k Y).homology (m+n) :=
  (resolutionEquiv k (hP.tail m) hQ e Y n).trans (tailEquiv k hP m n Y hn)

/-- Transport the universal extension along a given identification of the syzygy. -/
def extension (e : P.syzygy m ≅ Q.obj 0) : (P.complex k (Q.obj 0)).homology m :=
  yoneda k hP (hP.tail m) (Uₘ) ((P.tail m).zeroClass k _ e.hom)

theorem dimensionShift_apply (e : P.syzygy m ≅ Q.obj 0) (hn : 0 < n)
    (x : (Q.complex k Y).homology n) :
    dimensionShift k hP hQ m n e Y hn x = yoneda k hP hQ (extension k hP m e) x := by
  change yoneda k hP (hP.tail m) (Uₘ) (pull k (hP.tail m) hQ e.hom Y n x) = _
  rw [pull_apply, yoneda_regrade, ← yoneda_assoc, regrade_trans]
  rfl

end CatLib.Augmented
