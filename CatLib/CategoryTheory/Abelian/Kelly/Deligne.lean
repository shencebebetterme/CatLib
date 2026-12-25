/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:18:12 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Criterion
public import CatLib.CategoryTheory.Abelian.Deligne


/-! # The tensor product criterion with CatLib's Deligne product

For a field the restriction functor in the abelian case agrees
definitionally with the one used in the library's bundled product.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable {k : Type u} [Field k]
  {C D : Type u} [SmallCategory C] [SmallCategory D]
  [Abelian C] [Abelian D] [Linear k C] [Linear k D]

variable {P : Type u} [SmallCategory P] [Preadditive P] [Linear k P] [HasFiniteColimits P]

/-- Any Deligne tensor product, using abelian test categories in the next
universe, yields the universal property used by the criterion. -/
theorem ofDeligne {A : Type u} [SmallCategory A] [Abelian A] [Linear k A]
    (T : DeligneTensorProduct.{u,u+1} k C D A) : IsDeligne (k := k) T.tensor :=
  fun B _ _ _ => T.universal B

/-- Construct the bundled Deligne product on an abelian tensor product. -/
def toDeligne {A : Type u} [SmallCategory A] [Abelian A] [Linear k A]
    (T : Birex k C D A) (h : IsDeligne T) : DeligneTensorProduct.{u,u+1} k C D A :=
  ⟨T,fun B _ _ _ => h B⟩

theorem hasDeligne_iff :
    HasDeligne k C D ↔ ∃ (A : Type u) (_ : SmallCategory A) (_ : Abelian A) (_ : Linear k A),
      Nonempty (DeligneTensorProduct.{u,u+1} k C D A) := by
  constructor
  · rintro ⟨A,c,a,l,T,h⟩
    exact ⟨A,c,a,l,⟨toDeligne T h⟩⟩
  · rintro ⟨A,c,a,l,⟨T⟩⟩
    exact ⟨A,c,a,l,T.tensor,ofDeligne T⟩

/-- López Franco's Theorem 18 for CatLib's bundled universal property. -/
theorem deligne_iff {T : Birex k C D P} (h : IsKelly T) :
    (∃ (A : Type u) (_ : SmallCategory A) (_ : Abelian A) (_ : Linear k A),
      Nonempty (DeligneTensorProduct.{u,u+1} k C D A)) ↔ Nonempty (Abelian P) :=
  hasDeligne_iff.symm.trans h.criterion

/-- The equivalence preserves the given exterior products. -/
theorem compare {T : Birex k C D P} (h : IsKelly T)
    {A : Type u} [SmallCategory A] [Abelian A] [Linear k A]
    (U : DeligneTensorProduct.{u,u+1} k C D A) :
    ∃ E : P ≌ A, E.functor.Linear k ∧ E.inverse.Linear k ∧
      Nonempty (T.obj ⋙ E.functor ≅ U.tensor.obj) :=
  h.equivalent (ofDeligne U)

end CatLib.Kelly
