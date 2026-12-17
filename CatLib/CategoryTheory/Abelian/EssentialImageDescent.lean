/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:56:37 +08:00
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Descent of essential-image membership along presentations

When the target has no chosen abelian structure, it is enough to preserve
the individual cokernels computed in the two source categories. This is
useful for categories of module functors in different universes.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [HasZeroMorphisms D] [Abelian E] (K : C ⥤ D) [K.Full]
    [K.PreservesZeroMorphisms] [∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) K]

/-- The cokernel of a morphism between objects in the essential image of
a full functor preserving cokernels is again in the essential image. -/
theorem mem_essImage_of_isCokernel {X Y : D} {f : X ⟶ Y} {c : CokernelCofork f}
    (hc : IsColimit c) (hx : K.essImage X) (hy : K.essImage Y) : K.essImage c.pt := by
  obtain ⟨A, ⟨a⟩⟩ := hx
  obtain ⟨B, ⟨b⟩⟩ := hy
  let t := K.preimage (a.hom ≫ f ≫ b.inv)
  exact ⟨cokernel t, ⟨IsColimit.coconePointsIsoOfNatIso
    (isColimitOfHasCokernelOfPreservesColimit K t) hc
    (parallelPairIso _ _ _ _ a b (by simp [t]) (by simp))⟩⟩

/-- Present the object by two members of a covering family, and apply G.
The image need only belong to the essential image of K on that family. -/
theorem mem_essImage_of_covering_family (G : E ⥤ D) [G.PreservesZeroMorphisms]
    [∀ {X Y : E} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) G]
    {ι : Type*} (H : ι → E) (cover : ∀ X : E, ∃ (i : ι) (p : H i ⟶ X), Epi p)
    (mem : ∀ i, K.essImage (G.obj (H i))) (X : E) : K.essImage (G.obj X) := by
  obtain ⟨i, p, ep⟩ := cover X
  obtain ⟨j, q, eq⟩ := cover (kernel p)
  let c := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel p)
  let h := isCokernelEpiComp c q rfl
  exact mem_essImage_of_isCokernel K (CokernelCofork.mapIsColimit _ h G) (mem j) (mem i)

end CatLib
