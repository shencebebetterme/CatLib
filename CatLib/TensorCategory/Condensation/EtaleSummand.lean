/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:24:23 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.BraidedModules
public import CatLib.TensorCategory.Module.AlgebraQuotient
public import CatLib.TensorCategory.Module.AlgebraTensor
public import CatLib.TensorCategory.Module.RegularAlgebraModule
public import CatLib.TensorCategory.Module.SeparableAlgebra

/-! # Direct summands of the regular module of an étale algebra

The projection to a summand of a commutative algebra is a bimodule map
for the left action induced by the braiding. Descending multiplication
along this map presents the summand as an algebra quotient. Its section
on underlying objects suffices for separability to descend as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules

open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {A : C} [MonObj A] {M : RightModules A}

/-- A right-linear map from a commutative algebra intertwines the left actions. -/
def fromRegularBimodule [IsCommMonObj A] (p : regular A ⟶ M) :
    Bimod.regular (Mon.mk A) ⟶ braidedBimodule (Mon.mk A) M where
  hom := p.f
  left_act_hom := by
    change μ[A] ≫ p.f = A ◁ p.f ≫ (β_ A M.A).hom ≫ M.a
    rw [braiding_naturality_right_assoc, hom_comm]
    change μ[A] ≫ p.f = (β_ A A).hom ≫ μ[A] ≫ p.f
    rw [← Category.assoc, IsCommMonObj.mul_comm]
  right_act_hom := (hom_comm A p).symm

variable [Abelian C] [MonoidalPreadditive C] [RigidCategory C]

/-- Every direct summand of the regular module of an étale algebra is itself
étale, with the projection a homomorphism of algebras. -/
theorem etale_of_regular_retract (a : IsEtaleAlgebraObject A) (r : Retract M (regular A)) :
    ∃ _ : MonObj M.A, IsEtaleAlgebraObject M.A ∧ IsMonHom (show A ⟶ M.A from r.r.f) := by
  let := a.1
  let p : A ⟶ M.A := r.r.f
  have ip : r.i.f ≫ p = 𝟙 M.A :=
    congrArg (fun f : M ⟶ M => f.f) r.retract
  let : IsSplitEpi p := IsSplitEpi.mk' ⟨r.i.f, ip⟩
  let q := fromRegularBimodule r.r
  let : Epi q.hom := inferInstanceAs (Epi p)
  let : MonObj M.A := Bimodule.AlgebraQuotient.monObj q
  let hp : IsMonHom p := Bimodule.AlgebraQuotient.isMonHom q
  refine ⟨_, ⟨⟨?_⟩, a.2.of_split_epi p⟩, hp⟩
  have : IsSplitEpi (p ⊗ₘ p) :=
    IsSplitEpi.mk' ⟨r.i.f ⊗ₘ r.i.f,
      by rw [tensorHom_comp_tensorHom, ip, tensorHom_id, id_whiskerRight]⟩
  apply (cancel_epi (p ⊗ₘ p)).mp
  rw [braiding_naturality_assoc, ← IsMonHom.mul_hom p, ← Category.assoc,
    IsCommMonObj.mul_comm]

end CatLib.RightModules
