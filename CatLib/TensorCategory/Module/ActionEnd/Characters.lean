/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:20:09 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.SimpleProbes
public import CatLib.TensorCategory.Module.ActionEnd.Tensor

/-! # The character map of an exact module category -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C M : Type*} [Category* C] [Category* M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

open FusionCenter
variable [FiniteAbelianCategory k M]

namespace InternalTrace
variable (t : InternalTrace k C M) (ex : IsExactModuleAction C M) (split : IsSplit k M)
local notation "A" => Sigma.fst (adjoint k C M)

open scoped TensorProduct

/-- The character map on the scalar extension of the Grothendieck group. -/
def characterMap : k ⊗[ℤ] GrothendieckGroup M →ₗ[k] ClassFunctions k C M :=
  (Finsupp.basisSingleOne.baseChange k).constr k (fun i : SimpleClass M => t.character i.rep)

theorem basis (i : SimpleClass M) :
    t.characterMap (1 ⊗ₜ[ℤ] Finsupp.single i 1) = t.character i.rep := by
  let b : Module.Basis (SimpleClass M) ℤ (GrothendieckGroup M) := Finsupp.basisSingleOne
  have e := Module.Basis.constr_basis (b.baseChange k) k (fun i => t.character i.rep) i
  rw [Module.Basis.baseChange_apply] at e
  exact e

include ex split in
theorem injective : Function.Injective t.characterMap :=
  Module.Basis.injective_constr_of_linearIndependent _ (t.independent ex split)

include ex in
/-- Additivity identifies this linear map on every object class. -/
theorem characterMap_class (m : M) :
    t.characterMap (1 ⊗ₜ[ℤ] objectGrothendieckClass k m) = t.character m := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) m
  induction s with
  | zero h =>
    rw [objectGrothendieckClass_zero k h, TensorProduct.tmul_zero, map_zero, character]
    exact (map_zero _).symm.trans (congrArg _ (h.eq_of_tgt _ _))
  | snoc S hs simple prev ih =>
    rw [objectGrothendieckClass_shortExact k S hs, TensorProduct.tmul_add, map_add, ih,
      t.character_shortExact ex S hs, objectGrothendieckClass_simple k S.X₃, basis]
    exact congrArg (_ + ·) (t.character_iso (SimpleClass.repOfIso S.X₃))

include ex in
/-- The Grothendieck action on the source intertwines with convolution by
the ordinary internal character on the target. -/
theorem intertwines (p : PivotalStructure C) (hp : t.Compatible p)
    {I : C ⥤ Center C} (a : Center.forget C ⊣ I) (X : C)
    (v : k ⊗[ℤ] GrothendieckGroup M) :
    t.characterMap ((LinearModuleCategory.actionOperator k C M X).baseChange k v) =
      star k a (adjoint k C M) (internalCharacter k a p X) (t.characterMap v) := by
  let Z := adjoint k C M
  let f := characterEnd k a p X
  let P := (phi k a Z).toLinearMap.comp t.characterMap
  have eq : P.comp ((LinearModuleCategory.actionOperator k C M X).baseChange k) =
      (Linear.rightComp k Z f.asHom).comp P := by
    let b : Module.Basis (SimpleClass M) ℤ (GrothendieckGroup M) := Finsupp.basisSingleOne
    apply (b.baseChange k).ext
    intro i
    have h : b i = objectGrothendieckClass k i.rep := by
      rw [objectGrothendieckClass_simple]; simp [b]
    rw [Module.Basis.baseChange_apply, h, LinearMap.comp_apply, LinearMap.baseChange_tmul,
      LinearModuleCategory.actionOperator_class]
    change phi k a Z (t.characterMap _) = f • phi k a Z (t.characterMap _)
    rw [characterMap_class t ex, characterMap_class t ex, ← phi_star, characterEnd_apply]
    exact congrArg _ (t.character_tensor p a hp X i.rep)
  apply (phi k a Z).injective
  rw [← characterEnd_apply k a p X, phi_star]
  exact LinearMap.congr_fun eq v

end InternalTrace

end CatLib.ActionEnd
