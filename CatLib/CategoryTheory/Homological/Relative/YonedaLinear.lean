/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:56:56 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.BaerSum
public import CatLib.CategoryTheory.Homological.Relative.PathSplice

/-! # Linear Yoneda comparison with the Baer operations

The local instances are specified by the adjunction and scalar ring.
The two realization theorems identify their operations by diagrams,
without referring to the computation of cohomology.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v
variable {C : Type u} [Category.{v} C] {D : Type*} [Category* D] [Abelian C]
  {U : C ⥤ D} {W W' X X' Y Y' Z Z' : C} {m n : ℕ}
open Bar Augmented
variable {L : D ⥤ C} (a : L ⊣ U) [Preadditive D] [U.Additive] [U.Faithful]
  [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (k : Type*) [CommRing k] [Linear k C]
local notation "R" => augmented (Adjunction.counit a)
local notation "res" => resolution a
local notation "H" => fun V N i => CatLib.Bar.relativeExt a V k N i
local notation "pc" => precompClass (Adjunction.counit a) k
namespace YonedaExtSucc

/-- Addition on the quotient. Its realization by Baer diagrams
is proved below for arbitrary representatives. -/
@[instance_reducible] def group (Z W : C) (n : ℕ) : AddCommGroup (YonedaExtSucc U Z W n) :=
  (etaEquiv a k Z W n).addCommGroup

/-- The module structure with the same underlying additive group. -/
@[instance_reducible] def scalars (Z W : C) (n : ℕ) :
    letI := group a k Z W n
    Module k (YonedaExtSucc U Z W n) :=
  letI := group a k Z W n
  AddEquiv.module k (etaEquiv a k Z W n).addEquiv

/-- The relative Yoneda isomorphism, linearly. -/
def linearEquiv (Z W : C) (n : ℕ) :
    letI := group a k Z W n
    letI := scalars a k Z W n
    YonedaExtSucc U Z W n ≃ₗ[k] H Z W (n+1) :=
  letI := group a k Z W n
  AddEquiv.linearEquiv k (etaEquiv a k Z W n).addEquiv

theorem baer_eq_add {S T A : ExtensionPath U W Z n} (h : ExtensionPath.Baer S T A) :
    letI := group a k Z W n
    A.toQuot = S.toQuot + T.toQuot := by
  let := group a k Z W n
  apply (etaEquiv a k Z W n).injective
  exact (h.eta a k).trans ((etaEquiv a k Z W n).addEquiv.map_add S.toQuot T.toQuot).symm

theorem realizes_add (S T : ExtensionPath U W Z n) (x : YonedaExtSucc U Z W n) :
    letI := group a k Z W n
    x = S.toQuot + T.toQuot ↔ ∃ A, ExtensionPath.Baer S T A ∧ A.toQuot = x := by
  constructor
  · intro h
    obtain ⟨A, d⟩ := S.exists_baer a k T
    exact ⟨A, d, (baer_eq_add a k d).trans h.symm⟩
  · rintro ⟨A, d, rfl⟩
    exact baer_eq_add a k d

theorem push_eq_smul {S T : ExtensionPath U W Z n} (c : k)
    (d : ExtensionPath.Maps (c • 𝟙 W) S T (𝟙 Z)) :
    letI := group a k Z W n
    letI := scalars a k Z W n
    T.toQuot = c • S.toQuot := by
  let := group a k Z W n
  let := scalars a k Z W n
  apply (etaEquiv a k Z W n).injective
  exact (ExtensionPath.eta_smul a k c d).trans
    ((linearEquiv a k Z W n).map_smul c S.toQuot).symm

theorem realizes_smul (c : k) (S : ExtensionPath U W Z n) (x : YonedaExtSucc U Z W n) :
    letI := group a k Z W n
    letI := scalars a k Z W n
    x = c • S.toQuot ↔ ∃ T, ExtensionPath.Maps (c • 𝟙 W) S T (𝟙 Z) ∧ T.toQuot = x := by
  constructor
  · intro h
    obtain ⟨T, d⟩ := S.push a k (c • 𝟙 W)
    exact ⟨T, d, (push_eq_smul a k c d).trans h.symm⟩
  · rintro ⟨T, d, rfl⟩
    exact push_eq_smul a k c d

end YonedaExtSucc

end CatLib
