/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:29:46 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.RexDeligne
public import CatLib.TensorCategory.RelativeSequence.TargetCriterion
public import CatLib.TensorCategory.Center.FiniteProducts
public import CatLib.CategoryTheory.Abelian.RightExactMonoidal

/-! # The Deligne target of a relative exact sequence -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ExteriorRight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open DeligneTensorProduct
set_option backward.isDefEq.respectTransparency false
open MonoidalOpposite
universe m
variable {k : Type v} [Field k] {C : Type*} {M : Type m} {N : Type (v+1)}
    [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    (T : DeligneTensorProduct.{v,v+1} k C M N)

private theorem monoidalModel {D E : Type*} [Category* D] [Category* E] [MonoidalCategory E]
    (d : D ≌ E) : ∃ _ : MonoidalCategory D, Nonempty d.functor.Monoidal := by
  let := Monoidal.transport d.symm
  exact ⟨inferInstance,⟨inferInstanceAs (Monoidal.equivalenceTransported d.symm).inverse.Monoidal⟩⟩

variable {D U : Type*} [Category.{v} D] [Category.{v} U]
    [Abelian D] [Linear k D] [FiniteAbelianCategory k D]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    (G : D ≌ RightExactLinearFunctor k M M) [G.functor.Linear k]
    (S : DeligneTensorProduct.{v,v+1} k C D U)

/-- Realize the Deligne product C ⊠ End(M) as endofunctors commuting
with right translations. Multiplication is transported from composition. -/
theorem deligneTarget :
    letI := rightAction T
    letI := additive T
    letI := linear T
    ∃ (_ : MonoidalCategory U) (d : U ≌ DualModuleCategory Cᴹᵒᵖ N k),
      Nonempty d.functor.Monoidal ∧ d.functor.Linear k ∧
      Nonempty (S.tensor.obj ⋙ d.functor ⋙ restriction T ≅ RexExterior.exterior T G) := by
  let := rightAction T
  let := additive T
  let := linear T
  let := restriction_linear T
  obtain ⟨a,ha,⟨j⟩⟩ := RexExterior.comparison T G S
  let r := (restriction T).asEquivalence
  let : r.functor.Linear k := restriction_linear T
  let : r.inverse.Linear k := CategoryTheory.Equivalence.inverseLinear k r
  let d := a.trans r.symm
  obtain ⟨_,b⟩ := monoidalModel d
  refine ⟨inferInstance,d,b,inferInstanceAs ((a.functor ⋙ r.inverse).Linear k),⟨?_⟩⟩
  exact Functor.isoWhiskerLeft (S.tensor.obj ⋙ a.functor) r.counitIso ≪≫ j

/-- Existence with no assumed model of End(M) or of the second product. -/
theorem exists_target :
    letI := rightAction T
    letI := additive T
    letI := linear T
    ∃ (E : Type (max m v)) (_ : Category.{v} E) (_ : Abelian E) (_ : Linear k E)
      (_ : FiniteAbelianCategory k E) (_ : MonoidalCategory E)
      (g : E ≌ RightExactLinearFunctor k M M)
      (V : Type (v+1)) (_ : Category.{v} V) (_ : Abelian V) (_ : Linear k V)
      (_ : FiniteAbelianCategory k V) (_ : MonoidalCategory V)
      (s : DeligneTensorProduct.{v,v+1} k C E V)
      (d : V ≌ DualModuleCategory Cᴹᵒᵖ N k),
      Nonempty g.functor.Monoidal ∧ g.functor.Linear k ∧
      Nonempty d.functor.Monoidal ∧ d.functor.Linear k ∧
      Nonempty (s.tensor.obj ⋙ d.functor ⋙ restriction T ≅ RexExterior.exterior T g) := by
  let := rightAction T
  let := additive T
  let := linear T
  obtain ⟨E,_,_,_,_,g,hg⟩ := RexExterior.model k M M
  obtain ⟨_,mg⟩ := monoidalModel g
  obtain ⟨V,_,_,_,_,⟨s⟩⟩ := exists_finiteAbelianDeligne.{v,v+1} k C E
  obtain ⟨_,d,hd⟩ := deligneTarget T g s
  exact ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,g,
    V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,s,d,mg,hg,hd⟩

end CatLib.RelativeSequence.ExteriorRight
