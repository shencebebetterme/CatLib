/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 07:53:41 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SimpleTransformations
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Natural transformations out of a split semisimple category

For additive linear functors the components at simple representatives are
independent. This gives a linear equivalence of Hom spaces, and a family
of sections or retractions at the simples extends to a natural splitting.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory Limits
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (k : Type*) [Field k] [Linear k C] [Linear k D] (split : IsSplit k C)
  (ss : ∀ X : C, IsFiniteSemisimple X)
  (F G : C ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]

include split in
/-- A family `uᵢ : F(Sᵢ) → G(Sᵢ)` automatically commutes with every map
between simple representatives, since `End(Sᵢ) = k`. -/
theorem natural_on_split_simples (u : ∀ i : SimpleClass C, F.obj i.rep ⟶ G.obj i.rep)
    (i j : SimpleClass C) (f : i.rep ⟶ j.rep) : F.map f ≫ u j = u i ≫ G.map f := by
  by_cases z : f = 0
  · simp [z]
  let := isIso_of_hom_simple z
  have h : i = j := by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso f⟩
  subst j
  obtain ⟨r, hr⟩ := (split i.rep).2 (End.of f)
  have w : r • 𝟙 i.rep = f := by simpa [Algebra.algebraMap_eq_smul_one] using congrArg End.asHom hr
  simp [← w]

/-- Evaluation on simples identifies `Nat(F,G)` linearly with
`∏ᵢ Hom(F(Sᵢ),G(Sᵢ))`. No finiteness of the set of simples is needed. -/
def componentsLinearEquiv : (F ⟶ G) ≃ₗ[k] (∀ i : SimpleClass C, F.obj i.rep ⟶ G.obj i.rep) where
  toFun a i := a.app i.rep
  invFun u := extend F G ss u (natural_on_split_simples k split F G u)
  left_inv a := by
    ext X
    apply map_ext_simple F (ss X)
    intro i b
    rw [NatTrans.naturality, extend_rep, NatTrans.naturality]
  right_inv u := funext (extend_rep F G ss u _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include split ss in
/-- If the source has finitely many simples and the target has finite-dimensional
Hom spaces, `Nat(F,G)` is finite-dimensional. -/
theorem finiteDimensional_natTrans [Finite (SimpleClass C)]
    [∀ i : SimpleClass C, FiniteDimensional k (F.obj i.rep ⟶ G.obj i.rep)] :
    FiniteDimensional k (F ⟶ G) := (componentsLinearEquiv k split ss F G).symm.finiteDimensional

include split ss in
/-- A transformation is a split epimorphism if each `α_{Sᵢ}` has a section. -/
theorem splitEpi_of_simple_components (a : F ⟶ G) [∀ i : SimpleClass C, IsSplitEpi (a.app i.rep)] :
    IsSplitEpi a := by
  let s := (componentsLinearEquiv k split ss G F).symm (fun i => section_ (a.app i.rep))
  refine IsSplitEpi.mk' ⟨s, (componentsLinearEquiv k split ss G G).injective ?_⟩
  funext i
  have w := congrFun ((componentsLinearEquiv k split ss G F).apply_symm_apply
    (fun j => section_ (a.app j.rep))) i
  change s.app i.rep ≫ a.app i.rep = 𝟙 _
  rw [show s.app i.rep = section_ (a.app i.rep) from w, IsSplitEpi.id]

include split ss in
/-- A transformation is a split monomorphism if each `α_{Sᵢ}` has a retraction. -/
theorem splitMono_of_simple_components (a : F ⟶ G) [∀ i : SimpleClass C, IsSplitMono (a.app i.rep)] :
    IsSplitMono a := by
  let s := (componentsLinearEquiv k split ss G F).symm (fun i => retraction (a.app i.rep))
  refine IsSplitMono.mk' ⟨s, (componentsLinearEquiv k split ss F F).injective ?_⟩
  funext i
  have w := congrFun ((componentsLinearEquiv k split ss G F).apply_symm_apply
    (fun j => retraction (a.app j.rep))) i
  change a.app i.rep ≫ s.app i.rep = 𝟙 _
  rw [show s.app i.rep = retraction (a.app i.rep) from w, IsSplitMono.id]
end CatLib.Semisimple
