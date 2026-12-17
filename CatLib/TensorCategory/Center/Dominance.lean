/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:06:13 +08:00
-/
module

public import CatLib.TensorCategory.Center.Finite
public import CatLib.CategoryTheory.Abelian.ExtendSimple
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit
public import CatLib.TensorCategory.Module.RegularBimoduleCenterLinear

/-! # Dominance of the forgetful functor (EGNO 7.13.11)

In the regular bimodule description, forgetting amounts to evaluating at
the tensor unit. The key point in 7.12.13 is that one can reach any object
as a quotient. We realize the required quotient by the central induction
end. Simplicity of the unit is essential for the extension step.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

namespace BimoduleFunctor
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- All regular bimodule endofunctors are exact, as required for the dual
category in 7.13.8. The proof uses the translation description. -/
theorem regular_exact (T : BimoduleFunctor C C C C) :
    PreservesFiniteLimits T.toFunctor ∧ PreservesFiniteColimits T.toFunctor := by
  let X := T.toFunctor.obj (𝟙_ C)
  let := (tensorRightAdjunction (ᘁX) X).isRightAdjoint
  let := (tensorRightAdjunction X (Xᘁ)).isLeftAdjoint
  exact ⟨preservesFiniteLimits_of_natIso (regularFunctorIso C T),
    preservesFiniteColimits_of_natIso (regularFunctorIso C T)⟩

end BimoduleFunctor

namespace CentralEnd
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]

/-- At the tensor unit the end evaluation is epi. Extend a projective
presentation of V to a natural transformation, then use universality. -/
theorem epi_evaluation_unit (split : IsSplit k C) (V E : C)
    (ev : tensorLeft E ⟶ tensorRight V)
    (bij : ∀ A : C, Function.Bijective (fun f : A ⟶ E => (tensoringLeft C).map f ≫ ev)) :
    Epi (ev.app (𝟙_ C)) := by
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  obtain ⟨P⟩ := EnoughProjectives.presentation V
  let := P.projective
  let := P.epi
  let := (tensorLeftAdjunction P.p (P.pᘁ)).isRightAdjoint
  let p := (ρ_ P.p).hom ≫ P.f ≫ (λ_ V).inv
  obtain ⟨α, hα⟩ := (SimpleProjectiveCovers.choose k C).exists_natTrans_of_simple k split
    (tensorLeft P.p) (tensorRight V) (fun X _ => projective_tensor_right P.p X) (𝟙_ C) p
  obtain ⟨f, hf⟩ := (bij P.p).surjective α
  have eq : ((tensoringLeft C).map f).app (𝟙_ C) ≫ ev.app (𝟙_ C) = p :=
    (congrArg (fun t : tensorLeft P.p ⟶ tensorRight V => t.app (𝟙_ C)) hf).trans hα
  exact epi_of_epi_fac eq

/-- Every object is already a quotient of an underlying central object.
This works over a split finite tensor category in any characteristic. -/
theorem exists_central_epi (split : IsSplit k C) (V : C) :
    ∃ (Z : Center C) (p : Z.1 ⟶ V), Epi p := by
  choose E ev bij using fun W : C => exists_end k W
  let Z := (adjunction E ev bij).1.obj V
  let := epi_evaluation_unit k split V (E V) (ev V) (bij V)
  exact ⟨Z, (ρ_ (E V)).inv ≫ (ev V).app (𝟙_ C) ≫ (λ_ V).hom, by infer_instance⟩

/-- In fact the counit of *any* right adjoint to the forgetful functor is epi. -/
theorem epi_counit (split : IsSplit k C) {I : C ⥤ Center C}
    (adj : Center.forget C ⊣ I) (V : C) : Epi (adj.counit.app V) := by
  obtain ⟨Z, p, hp⟩ := exists_central_epi k split V
  exact epi_of_epi_fac (show (Center.forget C).map (adj.homEquiv Z V p) ≫ adj.counit.app V = p
    from (adj.homEquiv Z V).symm_apply_apply p)

/-- Corollary 7.13.11 under the finite tensor hypothesis of 7.12.13. -/
theorem dominant_forget [IsAlgClosed k] : IsDominant (Center.forget C) := by
  intro V
  obtain ⟨Z, p, hp⟩ := exists_central_epi k (split_of_isAlgClosed C k) V
  exact ⟨Z, Z.1, 𝟙 _, p, inferInstance, hp⟩

end CentralEnd
end CatLib
