/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:00:46 +08:00
-/
import CatLib.TensorCategory.GrothendieckDimension

/-! # EGNO 1.5.4 and §4.5 with no finite-abelian hypothesis -/

open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.GrothendieckRing
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C]

example {X : C} (s t : ObjectCompositionSeries X) : s.length = t.length :=
  congrArg Multiset.card (s.jordanHolder t)

example {X : C} (h : HasFiniteLength X) (n : ℕ) (F : Fin (n + 1) →o Subobject X) :
    ∃ s : ObjectCompositionSeries X, ∀ i, s.Contains (F i).arrow :=
  h.exists_refinement F

example (S : ShortComplex C) (h : S.ShortExact) (a : ObjectCompositionSeries S.X₁)
    (b : ObjectCompositionSeries S.X₂) (c : ObjectCompositionSeries S.X₃) :
    b.factors = a.factors + c.factors :=
  ObjectCompositionSeries.factors_add h a b c

variable (k : Type*) [Field k] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]

section
variable [MultiringCategory k C]

example (i j l : SimpleClass C) (s : ObjectCompositionSeries (i.rep ⊗ j.rep)) :
    compositionMul k (Finsupp.single i 1) (Finsupp.single j 1) l = (s.factors.count l : ℤ) :=
  compositionMul_single k i j l s

example (x y z : GrothendieckGroup C) :
    compositionMul k (compositionMul k x y) z = compositionMul k x (compositionMul k y z) :=
  compositionMul_assoc k x y z

end

section
variable [RingCategory k C] [RightRigidCategory C]

example : (compositionPositiveBasis (C := C) k).IsTransitive :=
  compositionPositiveBasis_isTransitive k

example {D : Type*} [Category* D] [Abelian D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [RingCategory k D] [RightRigidCategory D]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    (F : C ⥤ D) [F.Additive] (q : QuasiTensorStructure k F) (X : C) :
    (compositionPositiveBasis k).fpDim (of (F.obj X)) =
      (compositionPositiveBasis k).fpDim (of X) :=
  q.fpDim_map k X

end

#print axioms ObjectCompositionSeries.jordanHolder
#print axioms ObjectCompositionSeries.jordanHolder_of_iso
#print axioms ObjectCompositionSeries.factors_add
#print axioms HasFiniteLength.exists_refinement
#print axioms objectGrothendieckClass_shortExact
#print axioms GrothendieckRing.coordinates
#print axioms GrothendieckRing.compositionMul_single
#print axioms GrothendieckRing.compositionMul_assoc
#print axioms GrothendieckRing.compositionPositiveBasis_isUnital
#print axioms GrothendieckRing.compositionPositiveBasis_isTransitive
#print axioms QuasiTensorStructure.fpDim_map
