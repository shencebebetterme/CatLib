/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:45:49 +08:00
-/
import CatLib.RepresentationTheory.Projective.ConjugateOfEquivalence

/-! The degree comparison in EGNO 7.12.24 is valid in arbitrary characteristic. -/

open CategoryTheory CatLib CatLib.ProjectiveRep CatLib.FiniteGroupRepresentations
universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {H K : Subgroup G}
    {ψ : H → H → kˣ} {χ : K → K → kˣ}
    (hψ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) H ψ) (h1 : ψ 1 1 = 1)
    (hχ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) K χ) (h1' : χ 1 1 = 1)

example (g : G) :
    letI := ProjectiveRep.abelian hψ h1
    letI := ProjectiveRep.linearModuleCategory hψ h1
    (∃ f ∈ ModuleFrame.degree (ProjectiveRep.regular hψ h1) g, f ≠ 0) ↔ g ∈ H :=
  regular_degree_support hψ h1 g

example (E : ModuleEquivalence (FDRep k G) (ProjectiveRep ψ) (ProjectiveRep χ)) (x : G)
    (i : (ModuleFrame.translation k (ProjectiveRep χ) x).functor.obj
      ((LeftActionModules.mapFunctor (functionAlgebra k G).X E.toFunctor).obj
        (ProjectiveRep.regular hψ h1)) ≅ ProjectiveRep.regular hχ h1') :
    ProjectiveRep.Conjugate ψ χ :=
  conjugate_of_translation_iso hψ h1 hχ h1' E x i

include hψ h1 hχ h1' in
example (E : ModuleEquivalence (FDRep k G) (ProjectiveRep ψ) (ProjectiveRep χ)) :
    ProjectiveRep.Conjugate ψ χ :=
  conjugate_of_equivalence hψ h1 hχ h1' E

#print axioms CatLib.ProjectiveRep.regular_isSeparator
#print axioms CatLib.ProjectiveRep.conjugate_of_equivalence
#print axioms CatLib.ProjectiveRep.regular_homogeneous
#print axioms CatLib.ProjectiveRep.regular_degree_support
#print axioms CatLib.FiniteGroupRepresentations.ModuleFrame.map_homogeneous
#print axioms CatLib.FiniteGroupRepresentations.ModuleFrame.translate_homogeneous
#print axioms CatLib.FiniteGroupRepresentations.ModuleFrame.iso_homogeneous
#print axioms CatLib.ProjectiveRep.conjugate_of_regular_basis
#print axioms CatLib.ProjectiveRep.conjugate_of_translation_iso
