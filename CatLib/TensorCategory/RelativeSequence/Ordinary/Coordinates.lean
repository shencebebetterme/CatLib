/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:38:12 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Ordinary.Kernel
public import CatLib.TensorCategory.RelativeSequence.DualTransport

/-! # The action on sums of units in fiber coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.TensorExactSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical CatLib.FiniteVectorSpaces
open FiniteTensorCategory RelativeSequence
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {A B C : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
    {F : B ⥤ C} [F.Monoidal] [F.Additive] [IsTensorFunctor k F] (s : TensorExactSequence i F)

namespace Ordinary
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
attribute [local instance] idTensor sub finite inc
local notation "T" => tensorKernel (𝟭 C)
local notation "J" => (T).ι
local notation "K" => (T).FullSubcategory
local notation "E" => (units k C).vectors k
local notation "P" => s.vectors k
local notation "G" => i ⋙ F
local notation "R" => restrict k s

local notation "L" => (E).F
local notation "W" => (P).F

/-- The action on sums of units is carried by the unit Hom equivalence
to the action on vector spaces through the kernel fiber functor. -/
def coordinates :
    letI := RestrictAction.action (R) (K)
    ModuleEquivalence A (K) (P).Vec := by
  let := RestrictAction.action (R) (K)
  let e : (K) ⥤ (P).Vec := (L)
  let : e.IsEquivalence := equivalence k C
  have pair (X Y : A) : μ (W) X Y =
      μ (L) ((R).obj X) ((R).obj Y) ≫ (L).map (μ (R) X Y) := by
    apply ObjectProperty.hom_ext
    let H := UnitHom.Small.functor (C := C) k
    change μ H ((G).obj X) ((G).obj Y) ≫ H.map (μ (G) X Y) =
      (μ H ((G).obj X) ((G).obj Y) ≫ H.map (𝟙 _ ≫ 𝟙 _)) ≫ H.map (μ (G) X Y)
    rw [Category.id_comp,H.map_id,Category.comp_id]
  have unit : ε (W) = ε (L) ≫ (L).map (ε (R)) := by
    apply ObjectProperty.hom_ext
    let H := UnitHom.Small.functor (C := C) k
    change ε H ≫ H.map (ε (G)) = (ε H ≫ H.map (𝟙 _ ≫ 𝟙 _)) ≫ H.map (ε (G))
    rw [Category.id_comp,H.map_id,Category.comp_id]
  let : e.LaxLeftLinear A := {
    μₗ X m := μ (L) ((R).obj X) m
    μₗ_naturality_left := fun f m => μ_natural_left (L) ((R).map f) m
    μₗ_naturality_right := fun X _ _ f => μ_natural_right (L) ((R).obj X) f
    μₗ_associativity := by
      intro X Y m
      let x := (R).obj X
      let y := (R).obj Y
      change μ (L) ((R).obj (X ⊗ Y)) m ≫
        (L).map (δ (R) X Y ▷ m ≫ (α_ x y m).hom) =
        (δ (W) X Y ▷ (L).obj m ≫ (α_ ((L).obj x) ((L).obj y) ((L).obj m)).hom) ≫
        (L).obj x ◁ μ (L) y m ≫ μ (L) x (y ⊗ m)
      apply (cancel_epi (μ (W) X Y ▷ (L).obj m)).mp
      rw [Category.assoc,whiskerRight_μ_δ_assoc, pair,comp_whiskerRight,
        Category.assoc,μ_natural_left_assoc,← (L).map_comp,← Category.assoc,
        whiskerRight_μ_δ_assoc,Category.assoc,Functor.LaxMonoidal.associativity]
    μₗ_unitality := by
      intro m
      change η (W) ▷ (L).obj m ≫ (λ_ _).hom =
        μ (L) ((R).obj (𝟙_ A)) m ≫ (L).map (η (R) ▷ m ≫ (λ_ m).hom)
      apply (cancel_epi (ε (W) ▷ (L).obj m)).mp
      rw [whiskerRight_ε_η_assoc,unit,comp_whiskerRight,Category.assoc,
        μ_natural_left_assoc,← (L).map_comp,← Category.assoc,whiskerRight_ε_η_assoc,
        Category.assoc,← Functor.LaxMonoidal.left_unitality] }
  let := ModuleLineator.strong (C := A) e
  exact { toFunctor := e }

end Ordinary
end CatLib.TensorExactSequence
