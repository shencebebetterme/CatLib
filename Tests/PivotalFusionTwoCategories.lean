import papers.PivotalFusionTwoCategories
import CatLib.TwoCategory.StateSum.Pivotal.PointedFolds
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Finite

/-! Standalone applications of the pivotal 2-category results. -/

noncomputable section
open CategoryTheory CatLib CatLib.TwoCategory CatLib.TwoCategory.StateSum

namespace PivotalFusionTwoCategoriesTests

section Surface
variable {B : Type*} [Bicategory B] [Bicategory.Strict B] {G : Gray.MonoidStructure B}
  {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] {S : Surface G}

-- Input the three pieces separately. Neither orientation is assumed spherical.
example (h : Gray.IsPrefusion k G) (c : S.Circular) (d : S.FoldAdjoints) (n : S.Nested)
    {X Y : B} {u : X ⟶ Y} (a : u ⟶ u) : S.backCap a = S.frontCap a :=
  Chen.theorem_B_trace ⟨c,d,n⟩ k h a

-- Existing clients of the fusion API can forget completeness.
example (h : Gray.IsFusion k G) (t : S.PivotalTraceData) : S.Spherical :=
  h.spherical t

-- All four evaluations, including the source cups, agree.
example (h : Gray.IsPrefusion k G) (t : S.PivotalTraceData) : S.FourClosures := by
  let := h.finite.toLocallyFiniteSemisimple
  let := h.simple
  intro X Y f a
  exact t.fourClosures k h.linear h.finite.decomposition h.finite.finiteSimples a
end Surface

section Bimodules
variable (C : Type 1) [Category.{0} C] [FusionCategory ℂ C]

example {P : Planar (BimCat ℂ C)} (c : Compatible P) : PivotalStructure C :=
  BimCat.pivot ℂ C c

example {G : Gray.MonoidStructure (BimCat ℂ C)} [SimpleObject G.unit]
    (lin : Gray.TensorLinear ℂ G) {S : Surface G} (c : S.Circular) :
    (BimCat.pivot ℂ C S.compatible).IsTraceSpherical :=
  BimCat.pivot_trace_spherical ℂ C lin c

example (h : ¬ AdmitsPivotalStructure C) (P : Planar (BimCat ℂ C)) : IsEmpty (Compatible P) :=
  ⟨fun c => h (Chen.theorem_A_planar C c)⟩
end Bimodules

-- The noncommutative degree group checks reversal of the two tensor factors.
example : (Skeleton.surface (Equiv.Perm (Fin 3)) (ZMod 5)ˣ).PivotalTraceData :=
  Skeleton.pivotalTraceData _ _

end PivotalFusionTwoCategoriesTests

#print axioms Chen.theorem_A_planar
#print axioms Chen.theorem_A_pivotal
#print axioms Chen.theorem_A_presentation
#print axioms Chen.theorem_A_obstruction
#print axioms Chen.no_pivotal_of_no_spherical
#print axioms Chen.theorem_A_of_charge
#print axioms Chen.lemma_2_1
#print axioms Chen.corollary_3_1
#print axioms Chen.center_related_vec
#print axioms Chen.obstructions_of_unique_charge
#print axioms Chen.ratio_linked
#print axioms Chen.lemma_4_1
#print axioms Chen.proposition_4_2
#print axioms Chen.lemma_4_3
#print axioms Chen.ratio_tensor
#print axioms Chen.theorem_B
#print axioms Chen.theorem_B_trace
#print axioms Surface.PivotalTraceData.fourClosures
#print axioms Skeleton.pivotalTraceData
#print axioms ModCat.center_completion_obstruction
#print axioms DeloopingSurface.fourClosures_iff
#print axioms FusionCenter.no_pivot_of_unique_center_ribbon
