/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:04:39 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger
public import CatLib.CategoryTheory.Abelian.SimpleComponents
public import CatLib.TensorCategory.Ribbon.Vafa.Torsion

/-! # Unitarity of ribbon twists

In the setting of Galindo, *On braided and ribbon unitary fusion categories*,
Theorem 3.5, the unitarity of the twist can be checked separately from positivity.
A scalar of finite order acts unitarily on a simple object. Naturality and the
dagger then give unitarity on arbitrary objects, without a choice of
orthogonal splitting or a unitarity hypothesis on the braiding.
-/

@[expose] public section
namespace CatLib
open CategoryTheory FusionCenter
variable {C : Type*} [Category* C]

/-- For a scalar automorphism `e = z • 𝟙 X` of finite scalar order, its
adjoint acts by `z⁻¹`. -/
theorem IsUnitaryIso.of_scalar_torsion [Preadditive C] [Linear ℂ C] [CStarCategory C]
    {X : C} {e : X ≅ X} {z : ℂ} (eq : z • 𝟙 X = e.hom) (hz : IsOfFinOrder z) :
    IsUnitaryIso e := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
  have inv : star z = z⁻¹ := (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h hn.ne')).symm
  change dagger e.hom = e.inv
  apply (cancel_mono e.hom).mp
  rw [Iso.inv_hom_id, ← eq, CStarCategory.dagger_smul, DaggerCategory.dagger_id, inv,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
    inv_mul_cancel₀ hz.isUnit.ne_zero, one_smul]

/-- Unitarity of a natural automorphism `e` of the identity extends along
maps out of simples, by applying naturality to `dagger f`. -/
theorem unitary_app_of_simple (k : Type*) [Field k] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsMultifusionCategory k C] [DaggerCategory C] (e : 𝟭 C ≅ 𝟭 C)
    (h : ∀ i : SimpleClass C, IsUnitaryIso (e.app i.rep)) (X : C) :
    IsUnitaryIso (e.app X) := by
  change dagger (e.hom.app X) = e.inv.app X
  apply hom_ext_from_simple k
  intro i f
  have hn := congrArg dagger (e.hom.naturality (dagger f))
  simp only [Functor.id_map, DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger] at hn
  have hi : dagger (e.hom.app i.rep) = e.inv.app i.rep := h i
  rw [hi] at hn
  exact hn.symm.trans (e.inv.naturality f).symm

/-- Every ribbon twist in a complex braided fusion category with a compatible
C*-structure satisfies `dagger (r.θ.hom.app X) = r.θ.inv.app X`. -/
theorem RibbonStructure.twist_unitary [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    [BraidedCategory C] [CStarCategory C] (r : RibbonStructure C) (X : C) :
    IsUnitaryIso (r.θ.app X) := by
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass C)
  exact unitary_app_of_simple ℂ r.θ (fun i =>
    IsUnitaryIso.of_scalar_torsion (twistScalar_smul_id ℂ r i)
      (twistScalar_isOfFinOrder ℂ r i (Vafa.simpleTwist_isOfFinOrder ℂ r i))) X

end CatLib
