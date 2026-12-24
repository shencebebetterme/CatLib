/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:37:27 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.Postcomp
public import CatLib.CategoryTheory.Homological.Bar.PullClass

/-! # Central natural transformations in relative Ext

A natural endomorphism of the identity commutes with every extension
class. This covers the degree-zero cases of graded commutativity
without a simplicity hypothesis on the tensor unit.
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
variable [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (k : Type*) [CommRing k] [Linear k C]
variable {P : Augmented C} (r : P.Resolves U)
local notation "Ext" => fun V i => HomologicalComplex.homology (P.complex k V) i

namespace Augmented
variable {Q : Augmented C} (s : Q.Resolves U)

/-- Postcomposition by a morphism is the Yoneda product with its class. -/
theorem yoneda_zeroClass (x : Ext (Q.obj 0) n) (f : Q.obj 0 ⟶ Y) :
    yoneda k r s x (Q.zeroClass k Y f) = P.postClass k f n x := by
  obtain ⟨x, rfl⟩ := P.classOf_surjective k _ n x
  let l := r.lifting s n x.val x.property
  rw [zeroClass_apply, yoneda_classOf k r s x _ l, postClass_apply]
  apply congrArg (P.classOf k Y n)
  apply Subtype.ext
  change l.map 0 ≫ Q.d 0 ≫ f = x.val ≫ f
  rw [← assoc, l.start]

theorem yoneda_natural (z : 𝟭 C ⟶ 𝟭 C) (x : Ext (Q.obj 0) n) :
    regrade k P _ (Nat.zero_add n)
      (yoneda k r r (P.zeroClass k _ (z.app (P.obj 0))) x) =
    yoneda k r s x (Q.zeroClass k _ (z.app (Q.obj 0))) := by
  rw [yoneda_zeroClass]
  obtain ⟨x, rfl⟩ := P.classOf_surjective k _ n x
  rw [postClass_apply]
  exact pull_classOf k r r (fun i => z.app (P.obj i))
    (fun i => (z.naturality (P.d i)).symm) x (P.postCycle k (z.app _) n x)
      (z.naturality x.val).symm

end Augmented

end CatLib
