/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:33:53 +08:00
-/
import CatLib.Models.FiniteGroupRepresentations.ModuleTranslation
import CatLib.Models.FiniteGroupRepresentations.StabilizerBasis

/-! The convention for translated actions agrees with the stabilizer basis in EGNO 7.12.20. -/

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits CatLib
open CatLib.FiniteGroupRepresentations CatLib.FiniteGroupRepresentations.ModuleFrame
open scoped MonoidalLeftAction

universe u w
variable {k G : Type u} [Field k] [Group G] [Fintype G]
  {M : Type w} [Category.{u} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction (FDRep k G) M] [LinearModuleCategory (FDRep k G) M k]
  (S : LeftActionModules M (functionAlgebra k G).X)

example (g : G) (f : S.A ⟶ S.A) :
    f ∈ degree S g ↔ proj S g ≫ f = (functionAlgebra k G).X ⊴ₗ f ≫ S.a := Iff.rfl

example [Simple S] (g : G) (f : S.A ⟶ S.A) (hf : f ∈ degree S g) (nf : f ≠ 0) :
    IsIso f := isIso_of_mem S g f hf nf

example [IsAlgClosed k] [Simple S]
    (ind : iSupIndep (degree S)) (spans : ⨆ g, degree S g = ⊤) :
    ∃ (H : Subgroup G) (ψ : H → H → kˣ) (t : Module.Basis H k (S.A ⟶ S.A)),
      IsSubgroupAlgebraCochain (fun _ _ _ => 1) H ψ ∧ ψ 1 1 = 1 ∧
      (∀ g : H, t g ∈ degree S g.val) ∧ t 1 = 𝟙 S.A ∧
      ∀ g h, t g ≫ t h = (ψ g h : k) • t (g * h) :=
  exists_stabilizer_basis k G S.A (degree S) (id_mem S) (mul_mem S)
    (isIso_of_mem S) (scalar_of_mem S) ind spans (LeftActionModules.carrier_nonzero S)

#print axioms CatLib.FiniteGroupRepresentations.ModuleFrame.proj_one
#print axioms CatLib.FiniteGroupRepresentations.ModuleFrame.proj_assoc
#print axioms CatLib.FiniteGroupRepresentations.ModuleFrame.translation
#print axioms CatLib.FiniteGroupRepresentations.ModuleFrame.id_mem
#print axioms CatLib.FiniteGroupRepresentations.ModuleFrame.mul_mem
#print axioms CatLib.FiniteGroupRepresentations.ModuleFrame.isIso_of_mem
#print axioms CatLib.FiniteGroupRepresentations.ModuleFrame.scalar_of_mem
