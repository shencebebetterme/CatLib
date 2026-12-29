/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:22:26 +08:00
-/
module

public import CatLib.FusionCategory.Core.SmallRadical
public import CatLib.FusionCategory.Symmetric.IntegerSpherical

/-! # Nonpointed weakly anisotropic categories are nondegenerate in the weakly group-theoretical case -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable {k : Type u} {C : Type (u+1)} [Field k] [IsAlgClosed k] [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

open FusionCenter
attribute [local instance] fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

set_option quotPrecheck false
local notation "P" => invertibles k C
local notation "R" => (invertibles k C).centralizer
local notation "E" => invertibles k C ⊓ (invertibles k C).centralizer


set_option maxHeartbeats 850000

attribute [local instance] finiteSub subBraided
variable [CharZero k]
local notation "U" => (fusionUniversalGrading k C).neutralClasses
local notation "W" => (⊤ : ClosedSimpleClasses k C).centralizer

theorem symmetric_le_integral (S : Sub) (sym : S ≤ S.centralizer) :
    S ≤ integralClasses k C := by
  let := S.inheritedSymmetry sym
  apply (property_le_iff ..).mp
  intro X hx
  let Y : S.Category := ⟨X,hx⟩
  apply (integralClasses_iff k X).mpr
  have a := integral_of_symmetric_over k Y
  rw [fpDim_obj] at a
  exact a

/-- A symmetric subcategory whose simples fix the same centralizing
simple has positive Drinfeld traces and hence a fiber functor. -/
theorem tannakian_of_stabilizer {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Category* C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (S : ClosedSimpleClasses k C) (sym : S ≤ S.centralizer) (i : SimpleClass C)
    (central : ∀ g, S.mem g → Centralizes g.rep i.rep)
    (fix : ∀ g, S.mem g → Nonempty (g.rep ⊗ i.rep ≅ i.rep)) : S.Tannakian := by
  let := S.inheritedSymmetry sym
  apply (S.tannakian_iff sym).mpr
  apply IsPositiveSymmetricOver.isTannakian
  intro a
  let g := S.simpleEquiv a
  have d : drinfeldDimension k g.val.rep = 1 := by
    by_contra ne
    exact not_tensor_iso_of_drinfeldDimension k (central g.val g.property) ne
      (fix g.val g.property)
  let e := S.underlyingRepIso a
  have eq : drinfeldDimension k g.val.rep = drinfeldDimension k a.rep.obj :=
    quantumDimension_conjugate k e _ _ (drinfeldIso_natural e.hom)
  refine ⟨1,?_⟩
  rw [symmetricDimension_eq_drinfeldDimension,← drinfeldDimension_map k S.property.ι]
  exact eq.symm.trans (d.trans Nat.cast_one.symm)

theorem WeaklyAnisotropic.nondegenerate (w : WeaklyAnisotropic k C)
    (weak : IsWeaklyGroupTheoreticalFusion k C) (np : ¬ IsPointedTensorCategory (C := C)) :
    IsMugerNondegenerate C := by
  have sym : (W) ≤ (W).centralizer := centralizer_antitone le_top
  have le : (W) ≤ P := (symmetric_le_integral _ sym).trans
    ((integralClasses k C).pointed_iff_le_invertibles.mp (w.integral_pointed weak))
  have inc : (W) ≤ U := (w.radical_eq weak np) ▸
    (show (W) ≤ (E) from le_inf le (centralizer_antitone le_top))
  have ex : ∃ i : SimpleClass C, ¬ IsTensorInvertible i.rep := by
    by_contra! all
    exact np (fun X _ => (all (SimpleClass.of X)).of_iso (SimpleClass.repOfIso X))
  obtain ⟨i,hi⟩ := ex
  have t := tannakian_of_stabilizer (W) sym i
    (fun _ hg => hg i.rep (by rw [property_top]; trivial))
    (fun g hg => (((w.generalized weak np).degree_one_iff_stabilizer k hi g).mp (inc hg)).2)
  have ct : Characteristic (⊤ : Sub) := fun _ => map_top _
  have eq := w _ ct.centralizer t
  apply (isMugerNondegenerate_iff k).mpr
  intro j hj
  have mem : (W).mem j := by
    apply ((W).simple_rep j).mp
    rw [centralizer,centralizerClasses_property,property_top]
    exact (transparent_iff_simple k _).mpr hj
  rw [eq,bottom_eq_trivial] at mem
  exact mem

end CatLib.ClosedSimpleClasses
