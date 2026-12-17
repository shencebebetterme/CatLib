/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:25:35 +08:00
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import CatLib.CategoryTheory.Abelian.DeligneFunctor

/-! # Transporting the Deligne universal property in its two inputs

Changing both factors by linear equivalences induces an equivalence of
the categories of right exact bilinear functors. Apply this to the two
coalgebra presentations in the proof of EGNO 1.11.2(i).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Functor
set_option backward.isDefEq.respectTransparency false

universe v u
variable {k : Type*} [Field k]
    {C D A B P : Type*} [Category* C] [Category* D] [Category* A] [Category* B] [Category* P]
    [Abelian C] [Abelian D] [Abelian A] [Abelian B] [Abelian P]
    [Linear k C] [Linear k D] [Linear k A] [Linear k B] [Linear k P]
    (e : C ≌ A) (d : D ≌ B) [e.functor.Linear k] [d.functor.Linear k]

namespace RightExactBilinearFunctor
local instance symmLinear : e.symm.functor.Linear k :=
  inferInstanceAs (e.inverse.Linear k)

variable (k) (P)

/-- Precomposition of bilinear functors, including natural transformations. -/
def restrictEquivalences :
    RightExactBilinearFunctor k A B P ⥤ RightExactBilinearFunctor k C D P where
  obj F := F.precompose ⟨e.functor, inferInstanceAs (PreservesFiniteColimits e.functor),
    inferInstance⟩ ⟨d.functor, inferInstanceAs (PreservesFiniteColimits d.functor), inferInstance⟩
  map f := ObjectProperty.homMk (Functor.whiskerLeft (e.prod d).functor f.hom)

/-- The unit on the bilinear functor category, computed pointwise. -/
def restrictEquivalencesUnit : 𝟭 (RightExactBilinearFunctor k A B P) ≅
    restrictEquivalences k P e d ⋙ restrictEquivalences k P e.symm d.symm :=
  NatIso.ofComponents (fun F => ObjectProperty.isoMk _ <|
    (Functor.leftUnitor F.obj).symm ≪≫
      isoWhiskerRight (e.prod d).counitIso.symm F.obj) (by
    intro F G f
    ext X
    change f.hom.app X ≫ 𝟙 _ ≫ G.obj.map ((e.prod d).counitIso.inv.app X) =
      (𝟙 _ ≫ F.obj.map ((e.prod d).counitIso.inv.app X)) ≫ _
    rw [Category.id_comp, Category.id_comp]
    exact (f.hom.naturality ((e.prod d).counitIso.inv.app X)).symm)

instance : (restrictEquivalences k P e d).IsEquivalence :=
  Functor.IsEquivalence.mk' (restrictEquivalences k P e.symm d.symm)
    (restrictEquivalencesUnit k P e d) (restrictEquivalencesUnit k P e.symm d.symm).symm

end RightExactBilinearFunctor

open RightExactBilinearFunctor

/-- Pull back a specified Deligne product along two linear equivalences.
The product category stays fixed and only the exterior functor changes. -/
def DeligneTensorProduct.ofEquivalences (T : DeligneTensorProduct.{v,u} k A B P)
    (e : C ≌ A) (d : D ≌ B) [e.functor.Linear k] [d.functor.Linear k] :
    DeligneTensorProduct.{v,u} k C D P where
  tensor := (restrictEquivalences k P e d).obj T.tensor
  universal E _ _ _ := by
    have := T.universal E
    exact inferInstanceAs ((deligneRestriction k E T.tensor ⋙
      restrictEquivalences k E e d).IsEquivalence)

end CatLib
