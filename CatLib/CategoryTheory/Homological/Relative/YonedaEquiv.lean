/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:52:35 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.PathComparison

/-! # The Yoneda description of relative Ext in every positive degree

The quotient is formed before introducing a resolution or a ring of
scalars. Equality means exactly a finite zigzag of maps of extensions.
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

namespace ExtensionPath

theorem eta_eq_iff (S T : ExtensionPath U W Z n) :
    S.eta a k = T.eta a k ↔ Relation.EqvGen Step S T := by
  refine ⟨fun h => Quot.eq.mp (congr_of_eta_eq a k h), ?_⟩
  intro h
  induction h with
  | rel _ _ h => exact eta_eq a k h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ e e' => exact e.trans e'

end ExtensionPath

namespace YonedaExtSucc

/-- FGS (14). The equivalence sends a string to the product of the
classes obtained by lifting each of its short exact sequences. -/
def etaEquiv (Z W : C) (n : ℕ) : YonedaExtSucc U Z W n ≃ H Z W (n+1) := by
  refine Equiv.ofBijective (Quot.lift (ExtensionPath.eta a k)
    (fun _ _ d => ExtensionPath.eta_eq a k d)) ⟨?_, ?_⟩
  · rintro ⟨S⟩ ⟨T⟩ h
    exact ExtensionPath.congr_of_eta_eq a k h
  · intro x
    obtain ⟨S, e⟩ := ExtensionPath.eta_surjective a k x
    exact ⟨S.toQuot, e⟩

theorem etaEquiv_apply (S : ExtensionPath U W Z n) :
    etaEquiv a k Z W n S.toQuot = S.eta a k := rfl

end YonedaExtSucc

end CatLib
