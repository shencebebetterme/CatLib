/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:36:04 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.HomogeneousClass

/-! # Action of a string of extensions on homogeneous classes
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
open Augmented.Homogeneous

namespace ExtensionPath

/-- Apply successive connecting maps, recording the resulting degree. -/
def run (S : ExtensionPath U W Z n) (x : Homogeneous k P Z) : Homogeneous k P W :=
  tag k P W (S.act a k r x.1 x.2)

theorem run_tag (S : ExtensionPath U W Z n) (x : Ext Z m) :
    S.run a k r (tag k P Z x) = tag k P W (S.act a k r m x) := rfl

theorem run_snoc (S : ExtensionPath U W X n) (T : RelativeExtension U X Z)
    (x : Homogeneous k P Z) :
    (S.snoc T).run a k r x = S.run a k r ((one T).run a k r x) := by
  unfold run
  rw [act_snoc, tag_regrade]
  rfl

theorem run_scale (S : ExtensionPath U W Z n) (s : ℤ) (x : Homogeneous k P Z) :
    S.run a k r (scale k P s x) = scale k P s (S.run a k r x) :=
  congrArg (tag k P W (n := x.1+(n+1))) (map_zsmul (S.act a k r x.1) s x.2)

theorem run_natural {S : ExtensionPath U W Z n} {T : ExtensionPath U W' Z' n}
    {f : W ⟶ W'} {g : Z ⟶ Z'} (d : Maps f S T g) (x : Homogeneous k P Z) :
    post k P f (S.run a k r x) = T.run a k r (post k P g x) :=
  congrArg (tag k P W' (n := x.1+(n+1))) (act_natural a k r d x.1 x.2)

theorem run_id (S : ExtensionPath U W Z n) :
    S.run a k (res Z) (tag k (R Z) Z (identityClass k (R Z))) =
      tag k (R Z) W (S.eta a k) := by
  rw [run_tag, ← S.act_id a k, tag_regrade]

end ExtensionPath

end CatLib
