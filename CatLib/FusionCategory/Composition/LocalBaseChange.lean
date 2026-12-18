/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:07:58 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.TwistedLocalTransport
public import CatLib.FusionCategory.Witt.GluingTransport

/-! # Braided base change of local modules along an algebra isomorphism -/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory BraidedCategory Limits RightModules
set_option backward.isDefEq.respectTransparency false

open Functor.LaxMonoidal CentralMonObj
set_option maxHeartbeats 850000
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [BraidedCategory C]
    [MonoidalCategory D] [BraidedCategory D] {F : C ⥤ D} [F.Braided]
    {A : Mon C} {B : Mon D} [IsCommMonObj A.X] [IsCommMonObj B.X]
local instance source : CentralMonObj A.X := braidedCentralMonObj A
local instance target : CentralMonObj B.X := braidedCentralMonObj B
variable (e : BaseChange F A B)

theorem local_change (M : LocalModules A.X) :
    IsLocalModule B.X (e.functor.obj M.obj) := by
  have h := M.property
  change (doubleBraiding M.obj.A A.X).hom ≫ M.obj.a = M.obj.a at h
  change (doubleBraiding (F.obj M.obj.A) B.X).hom ≫ F.obj M.obj.A ◁ e.algebra.hom.hom ≫
    μ F M.obj.A A.X ≫ F.map M.obj.a = F.obj M.obj.A ◁ e.algebra.hom.hom ≫
    μ F M.obj.A A.X ≫ F.map M.obj.a
  erw [← Category.assoc, doubleBraiding_naturality_right, Category.assoc,
    ← μ_map_doubleBraiding_assoc, ← F.map_comp, h]

def change : LocalModules A.X ⥤ LocalModules B.X :=
  (IsLocalModule B.X).lift ((IsLocalModule A.X).ι ⋙ e.functor) (local_change e)

def change_ff [F.IsEquivalence] : (change e).FullyFaithful := by
  let q := Functor.FullyFaithful.ofFullyFaithful e.functor
  exact { preimage := fun f => (IsLocalModule A.X).homMk (q.preimage f.hom)
          map_preimage := fun f => ObjectProperty.hom_ext _ (q.map_preimage f.hom)
          preimage_map := fun f => ObjectProperty.hom_ext _ (q.preimage_map f.hom) }

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [PreservesColimitsOfShape WalkingParallelPair F]

@[instance_reducible] def changeBraided : (change e).Braided := by
  letI := BaseChange.monoidal e
  let m : (change e).Monoidal :=
    monoidalLift (IsLocalModule B.X) ((IsLocalModule A.X).ι ⋙ e.functor) (local_change e)
  refine { toMonoidal := m, braided := ?_ }
  let G := change e
  let U := forget B.X
  have comparison (M N : LocalModules A.X) :
      RightModules.tensorQuotient (G.obj M).obj (G.obj N).obj ≫ U.map (μ G M N) =
        μ F M.obj.A N.obj.A ≫ F.map (RightModules.tensorQuotient M.obj N.obj) := by
    have a : (μ G M N).hom = μ e.functor M.obj N.obj := by
      change μ e.functor M.obj N.obj ≫ e.functor.map (𝟙 (M.obj ⊗ N.obj)) = _
      rw [CategoryTheory.Functor.map_id,Category.comp_id]
    change _ ≫ (μ G M N).hom.f = _
    rw [a]
    exact e.quotient_μ M.obj N.obj
  intro M N
  apply U.map_injective
  apply (cancel_epi (RightModules.tensorQuotient (G.obj M).obj (G.obj N).obj)).mp
  rw [U.map_comp,U.map_comp,← Category.assoc,comparison]
  change _ ≫ F.map ((forget A.X).map (β_ M N).hom) =
    _ ≫ (forget B.X).map (β_ (G.obj M) (G.obj N)).hom ≫ U.map (μ G N M)
  erw [Category.assoc, ← F.map_comp, quotient_braiding A.X, F.map_comp,
    Functor.LaxBraided.braided_assoc, quotient_braiding_assoc B.X, comparison]
  rfl

end CatLib.LocalModules
