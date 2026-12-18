/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:15:04 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Trivializing
public import CatLib.TensorCategory.Module.SeparableAlgebra
public import CatLib.TensorCategory.Deequivariantization.Descent

/-! # Separability of the induced algebra implies perfection -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace TensorFunctor
universe v
variable (k : Type*) [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R) [R.Faithful]
local notation "A" => Mon.X (inducedUnitAlgebra a)
local notation "K" => modules a
local notation "T" => rightModuleMonad (A)

include k in
/-- A retract of a comparison object can be covered by a map lifted
from the source. Faithfulness lets us descend the map through that cover. -/
theorem equivalence_of_separable (s : IsSeparableAlgebraObject (A)) :
    (K).IsEquivalence := by
  let := a.isRightAdjoint
  let := R.additive_of_preserves_binary_products
  have cover (M : RightModules (A)) :
      Nonempty (Retract M ((K).obj (F.obj M.A))) := by
    obtain ⟨r⟩ := RightModules.nonempty_freeRetract s M
    exact ⟨r.trans (Retract.ofIso (freeIso a M.A))⟩
  let : (K).Faithful := ⟨fun h => R.map_injective (congrArg Monad.Algebra.Hom.f h)⟩
  let : (K).Full := by
    constructor
    intro X Y f
    obtain ⟨r⟩ := cover ((K).obj X)
    obtain ⟨q,hq⟩ := (map_bijective k a _ _).surjective r.r
    obtain ⟨p,hp⟩ := (map_bijective k a _ _).surjective (r.r ≫ f)
    dsimp only at hq hp
    have : Epi ((K).map q) := by rw [hq]; infer_instance
    let := (K).epi_of_epi_map (f := q) inferInstance
    have z : kernel.ι q ≫ p = 0 := by
      apply (K).map_injective
      rw [(K).map_comp,hp,← hq,← assoc,← (K).map_comp,kernel.condition]
      have zero : (K).map (0 : Limits.kernel q ⟶ X) = 0 := by
        apply Monad.Algebra.Hom.ext
        exact (R.map_zero _ _)
      rw [zero,zero_comp]
      apply Monad.Algebra.Hom.ext
      exact (R.map_zero _ _).symm
    refine ⟨Abelian.epiDesc q p z,?_⟩
    apply (cancel_epi ((K).map q)).mp
    rw [← (K).map_comp,Abelian.comp_epiDesc,hq,hp]
  let : (K).EssSurj := ⟨fun M => mem_essImage_of_retract
    (Functor.FullyFaithful.ofFullyFaithful _) (cover M).some⟩
  exact { }

include k in
theorem perfect_of_separable (s : IsSeparableAlgebraObject (A)) :
    PreservesFiniteColimits R := by
  let := equivalence_of_separable k a s
  let : PreservesFiniteColimits (T).forget := ⟨fun _ _ _ => by infer_instance⟩
  exact inferInstanceAs (PreservesFiniteColimits ((K) ⋙ (T).forget))

end TensorFunctor
end CatLib
