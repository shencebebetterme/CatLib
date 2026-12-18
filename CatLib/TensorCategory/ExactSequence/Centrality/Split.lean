/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:13:06 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Galois

/-! # Splitting the unit by averaging the translations -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace KernelOrbit
open TensorFunctor Functor.LaxMonoidal Functor.Monoidal Functor.OplaxMonoidal
variable {k : Type*} [Field k] {C D : Type*} {G : Type} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] [Group G] (r : KernelOrbit k F G)
    {R : D ⥤ C} (b : F ⊣ R) (n : IsNormalTensorFunctor F)
local notation "A" => Mon.X (inducedUnitAlgebra b)
local notation "e" => b.counit.app (𝟙_ D)

local notation "u" => MonObj.one (X := A)
variable [Fintype G] [NeZero (Fintype.card G : k)]

include r n in
theorem split : IsSplitMono (u) := by
  classical
  let a := (Fintype.card G : k)⁻¹ • ∑ g, r.translate b n g
  have fix (g : G) : a ≫ r.translate b n g = a := by
    unfold a
    rw [Linear.smul_comp,Preadditive.sum_comp]
    simp only [← translate_mul]
    exact congrArg ((Fintype.card G : k)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulRight g) (r.translate b n))
  have ua : u ≫ a = u := by
    unfold a
    rw [Linear.comp_smul,Preadditive.comp_sum]
    simp only [IsMonHom.one_hom,Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k,inv_smul_smul₀ (NeZero.ne _)]
  have fa : F.map a = F.map a ≫ e ≫ ε F ≫ F.map (u) := by
    apply (cancel_mono (r.evaluations b n)).mp
    apply biproduct.hom_ext
    intro g
    simp only [assoc,evaluations,biproduct.lift_π]
    erw [← F.map_comp_assoc,fix,← F.map_comp_assoc (u),IsMonHom.one_hom,one_counit,
      ε_η,comp_id]
  have z : a ≫ cokernel.π (u) = 0 := by
    apply F.map_injective
    rw [F.map_comp,fa]
    simp only [assoc,← F.map_comp,cokernel.condition,F.map_zero,comp_zero]
  have : Mono (u) := by
    let := IsSplitMono.mk' (f := F.map (u)) ⟨e ≫ ε F,by erw [← assoc,one_counit,η_ε]⟩
    exact F.mono_of_mono_map inferInstance
  apply IsSplitMono.mk'
  refine ⟨Abelian.monoLift (u) a z,?_⟩
  apply (cancel_mono (u)).mp
  rw [assoc,Abelian.monoLift_comp,ua,id_comp]

end KernelOrbit
end CatLib
