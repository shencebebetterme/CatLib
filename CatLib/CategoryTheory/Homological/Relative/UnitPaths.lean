/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:37:00 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.TensorPaths
public import CatLib.CategoryTheory.Homological.Relative.PathComparison

/-! # The Koszul sign for self-extensions of the unit in positive degree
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
variable {P : Augmented C} (r : P.Resolves U)
local notation "Ext" => fun V i => HomologicalComplex.homology (P.complex k V) i
open MonoidalCategory
variable [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
  [MonoidalCategory D] [U.Monoidal]
open Augmented.Homogeneous
namespace ExtensionPath

local notation "I" => 𝟙_ C

section
omit [Preadditive D] [U.Additive] [U.Faithful] [U.PreservesMonomorphisms]
  [U.PreservesEpimorphisms]

theorem leftUnit (T : ExtensionPath U X Y n) :
    Maps (λ_ X).hom (T.left (I)) T (λ_ Y).hom := by
  induction T with
  | one A => exact .one ⟨(λ_ A.middle).hom, leftUnitor_naturality A.i,
      (leftUnitor_naturality A.q).symm⟩
  | snoc S A ih => exact .snoc ih ⟨(λ_ A.middle).hom, leftUnitor_naturality A.i,
      (leftUnitor_naturality A.q).symm⟩

theorem rightUnit (T : ExtensionPath U X Y n) :
    Maps (ρ_ X).hom (T.right (I)) T (ρ_ Y).hom := by
  induction T with
  | one A => exact .one ⟨(ρ_ A.middle).hom, rightUnitor_naturality A.i,
      (rightUnitor_naturality A.q).symm⟩
  | snoc S A ih => exact .snoc ih ⟨(ρ_ A.middle).hom, rightUnitor_naturality A.i,
      (rightUnitor_naturality A.q).symm⟩

end

/-- Any two strings from the unit to itself act supercommutatively. -/
theorem run_unit (S : ExtensionPath U (I) (I) m) (T : ExtensionPath U (I) (I) n)
    (x : Homogeneous k P (I)) :
    T.run a k r (S.run a k r x) =
      scale k P ((-1)^((m+1)*(n+1))) (S.run a k r (T.run a k r x)) := by
  have hl (U₀ : ExtensionPath U (I) (I) n) := run_natural a k r U₀.leftUnit
  have hr := run_natural a k r S.rightUnit
  simp only [unitors_equal] at hl
  have e := congrArg (post k P (ρ_ (I)).hom)
    (S.run_tensor a k r T (post k P (ρ_ (I)).inv x))
  rw [hl, hr, post_scale, hr, hl, post_comp, Iso.inv_hom_id, post_id] at e
  exact e

/-- The graded commutativity law for two positive relative Ext classes. -/
theorem positive_commute (x : H (I) (I) (m+1)) (y : H (I) (I) (n+1)) :
    regrade k (R (I)) (I) (Nat.add_comm (m+1) (n+1))
      (yoneda k (res (I)) (res (I)) x y) =
        (-1 : ℤ)^((m+1)*(n+1)) • yoneda k (res (I)) (res (I)) y x := by
  obtain ⟨S, rfl⟩ := eta_surjective a k x
  obtain ⟨T, rfl⟩ := eta_surjective a k y
  have h := S.run_unit a k (res (I)) T (tag k (R (I)) (I) (identityClass k (R (I))))
  rw [run_id, run_id, run_tag, run_tag, scale_tag] at h
  exact (tag_eq k _ _ (Nat.add_comm _ _) _ _).mp h

end ExtensionPath

end CatLib
