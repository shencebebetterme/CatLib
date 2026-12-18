/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:22:38 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.RepresentUnit

/-! # Adjoint existence for an exact sequence with finite kernel -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

open Opposite Functor.Monoidal Functor.OplaxMonoidal
namespace TensorFunctor

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [RightRigidCategory C]
    [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {P : C} {u : 𝟙_ D ⟶ F.obj P}
    (h : ∀ Y : C, Function.Bijective (fun g : P ⟶ Y => u ≫ F.map g))

/-- Projection formula at the level of partial adjoints. -/
def imageHom (X Y : C) : (P ⊗ X ⟶ Y) ≃ (F.obj X ⟶ F.obj Y) :=
  let _ := mapExactPairing F X (Xᘁ)
  (tensorRightHomEquiv P X (Xᘁ) Y).trans <|
    (Equiv.ofBijective _ (h _)).trans <|
      (Iso.homCongr (Iso.refl _) (μIso F Y (Xᘁ)).symm).trans <|
        (tensorRightHomEquiv (𝟙_ D) (F.obj X) (F.obj (Xᘁ)) (F.obj Y)).symm.trans <|
          (λ_ _).homFromEquiv

theorem imageHom_natural {X Y Z : C} (f : Y ⟶ Z) (g : P ⊗ X ⟶ Y) :
    imageHom h X Z (g ≫ f) = imageHom h X Y g ≫ F.map f := by
  let := mapExactPairing F X (Xᘁ)
  simp only [imageHom,Equiv.trans_apply,Equiv.ofBijective_apply,Iso.homCongr_apply,
    Iso.refl_inv,Iso.symm_hom,μIso_inv,Category.id_comp,Iso.homFromEquiv,Equiv.coe_fn_mk,
    tensorRightHomEquiv_naturality,F.map_comp,Category.assoc]
  congr 1
  apply (tensorRightHomEquiv (𝟙_ D) (F.obj X) (F.obj (Xᘁ)) (F.obj Z)).injective
  rw [Equiv.apply_symm_apply,tensorRightHomEquiv_naturality,Equiv.apply_symm_apply]
  simp only [Category.assoc,δ_natural_left]

def corepresentImage (X : C) : (F ⋙ coyoneda.obj (op (F.obj X))).CorepresentableBy (P ⊗ X) where
  homEquiv {Y} := imageHom h X Y
  homEquiv_comp f g := imageHom_natural h f g

end

/-- Present an arbitrary target by two images. A partial left adjoint
defined on images is therefore defined everywhere. -/
theorem rightAdjoint_of_presentations {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {F : C ⥤ D}
    (q : ∀ Y, ∃ X, ∃ p : F.obj X ⟶ Y, Epi p)
    (rep : ∀ X, F.leftAdjointObjIsDefined (F.obj X)) : F.IsRightAdjoint := by
  apply Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
  funext Y
  apply propext
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨X,p,e⟩ := q Y
  obtain ⟨Z,r,t⟩ := q (Limits.kernel p)
  have z : (r ≫ kernel.ι p) ≫ p = 0 := by simp
  let w := CokernelCofork.IsColimit.ofπ' p z fun f hf => by
    have eq : kernel.ι p ≫ f = 0 := (cancel_epi r).mp (by simpa using hf)
    exact ⟨Abelian.epiDesc p f eq,Abelian.comp_epiDesc p f eq⟩
  exact Functor.leftAdjointObjIsDefined_of_isColimit w (by
    intro j
    cases j
    · exact rep Z
    · exact rep X)

end TensorFunctor

namespace TensorExactSequence
variable (k : Type*) [Field k] {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [FiniteTensorCategory k B] [TensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)

include s in
/-- Proposition 2.15, finite kernel implies existence of a left adjoint.
No finiteness assumption is needed on either of the other two terms. -/
theorem hasLeftAdjoint : F.IsRightAdjoint := by
  obtain ⟨P,u,h⟩ := s.representsUnit k
  exact TensorFunctor.rightAdjoint_of_presentations
    ((DominantBySubobjects.iff_quotients k).mp s.dominant)
    (fun X => (TensorFunctor.corepresentImage h X).isCorepresentable)

end TensorExactSequence
end CatLib
