/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:13:18 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.BraidingTrace
public import CatLib.Models.FiniteGroupRepresentations.TwistFiber
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple
public import CatLib.Models.FiniteGroupRepresentations.Isocategorical

/-! # The symmetry transported by a tensor equivalence is alternating -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory TannakaDuality.FiniteGroup
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G] [Fintype G]
local notation "RepG" => FDRep ℂ G
local notation "L" => Mon.X (functionAlgebra ℂ G)
local notation "B" => Pi.basisFun ℂ G
namespace Crossing

open Functor.Monoidal Functor.LaxMonoidal Limits Module

theorem trace_conjugate {X Y : FGModuleCat ℂ} (e : X ≅ Y)
    (f : X ⟶ X) (g : Y ⟶ Y) (h : f ≫ e.hom = e.hom ≫ g) :
    LinearMap.trace ℂ X f.hom.hom = LinearMap.trace ℂ Y g.hom.hom := by
  have eq : e.inv ≫ f ≫ e.hom = g := by rw [h, Iso.inv_hom_id_assoc]
  have eq' : (e.inv ≫ f) ≫ e.hom = g := (Category.assoc ..).trans eq
  have q := LinearMap.trace_comp_comm' (e.inv ≫ f).hom.hom e.hom.hom.hom
  change LinearMap.trace ℂ Y (((e.inv ≫ f) ≫ e.hom).hom.hom) =
    LinearMap.trace ℂ X ((e.hom ≫ e.inv ≫ f).hom.hom) at q
  rw [eq',Iso.hom_inv_id_assoc] at q
  exact q.symm

variable {H : Type} [Group H] (E : FDRep ℂ G ≌ FDRep ℂ H)
    [E.functor.Additive] [E.functor.Linear ℂ] [E.functor.Monoidal]
local notation "F" => E.functor
local notation "U" J:max => Action.forget (FGModuleCat ℂ) J

theorem underlying_iso : Nonempty ((F) ⋙ U H ≅ U G) := by
  let (V : RepG) : Projective V :=
    projective_of_semisimple (IsMultifusionCategory.semisimple (k := ℂ)) V
  have ex := exact_of_all_projective (((F) ⋙ U H) ⋙ (ModuleCat.isFG ℂ).ι)
  let P : FiniteFiberFunctor ℂ (RepG) :=
    { «F» := (F) ⋙ U H
      fiber := ⟨inferInstance, inferInstance, ex.1, ex.2,
        fun X => (inferInstance : FiniteDimensional ℂ ((F).obj X))⟩ }
  obtain ⟨J,i,_⟩ := exists_twistFiber ℂ G P
  exact ⟨i⟩

@[instance_reducible] def transported : SymmetricCategory (RepG) :=
  SymmetricCategory.ofFullyFaithful (F)

@[instance_reducible] def transportedBraided :
    letI := (transported E).toBraidedCategory
    (F).Braided := by
  letI := (transported E).toBraidedCategory
  refine { (inferInstance : (F).Monoidal) with braided := fun X Y => ?_ }
  let e := (μIso (F) X Y).symm ≪≫ β_ ((F).obj X) ((F).obj Y) ≪≫ μIso (F) Y X
  change (μIso (F) X Y).hom ≫ (F).map ((F).preimage e.hom) = _ ≫ (μIso (F) Y X).hom
  rw [Functor.map_preimage]
  exact Iso.hom_inv_id_assoc _ _

theorem transported_trace : PositiveTrace (transported E) := by
  obtain ⟨i⟩ := underlying_iso E
  let := (transported E).toBraidedCategory
  let := transportedBraided E
  intro V
  let e := (U H).mapIso (μIso (F) V V) ≪≫ i.app (V ⊗ V)
  let f := (β_ ((F).obj V) ((F).obj V)).hom.hom
  let g := (β_ V V).hom
  have comm : f ≫ e.hom = e.hom ≫ g.hom := by
    change (U H).map (β_ ((F).obj V) ((F).obj V)).hom ≫ (U H).map (μ (F) V V) ≫ i.hom.app (V ⊗ V) =
      ((U H).map (μ (F) V V) ≫ i.hom.app (V ⊗ V)) ≫ (U G).map g
    rw [← Category.assoc, ← Functor.map_comp, ← Functor.LaxBraided.braided,
      Functor.map_comp,Category.assoc,Category.assoc]
    exact congrArg ((U H).map (μ (F) V V) ≫ ·) (i.hom.naturality g)
  have d := trace_conjugate (i.app V) (𝟙 _) (𝟙 _) (by simp)
  change LinearMap.trace ℂ _ (LinearMap.id : Module.End ℂ ((F).obj V)) =
    LinearMap.trace ℂ _ (LinearMap.id : Module.End ℂ V) at d
  rw [LinearMap.trace_id, LinearMap.trace_id] at d
  exact (trace_conjugate e f g.hom comm).symm.trans ((trace_flip ((F).obj V)).trans d)

theorem transported_alternating (x : support (transported E).toBraidedCategory) :
    perfect (transported E) x x = 1 :=
  alternating _ (transported_trace E) x

end Crossing
end CatLib.FiniteGroupRepresentations
