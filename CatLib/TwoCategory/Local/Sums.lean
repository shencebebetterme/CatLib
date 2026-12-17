/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:02:09 +08:00
-/
module

public import CatLib.TwoCategory.Local.Product
public import CatLib.TwoCategory.Local.Splitting
public import CatLib.TwoCategory.Local.TwoVect.Sums

/-! # Sums and simple decompositions of local modules

Construct the sum holonomy by joint full faithfulness of the projections.
Conversely, split the idempotents of an underlying decomposition using
holonomy descent across each summand condensation.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.BraidedModCat
open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v u w t
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [MultifusionCategory k C] [BraidedCategory C]
  {ι : Type*}

/-- A chosen ordinary direct sum of the underlying objects carries
a local direct sum with the same projection and injection functors. -/
def sum {D : ι → BraidedModCat.{v,u} k C} {P : ModCat.{v,u} k C} [Fintype ι]
    (q : DirectSum (fun i => (D i).base) P) : DirectSum D (Product.total q.toProductCone) :=
  liftDirectSum q (Product.preserves_π q.toProductCone) (Product.preserves_ι q)

theorem hasFiniteSums (h : HasFiniteSums (ModCat.{v,u} k C)) :
    HasFiniteSums (BraidedModCat.{v,u} k C) := by
  intro n D
  obtain ⟨P,⟨q⟩⟩ := h n (fun i => (D i).base)
  exact ⟨_, ⟨sum (D := D) q⟩⟩

/-- Cauchy completeness passes to braided module categories. -/
theorem cauchyComplete (h : CauchyComplete (ModCat.{v,u} k C)) :
    CauchyComplete (BraidedModCat.{v,u} k C) :=
  ⟨hasFiniteSums h.1, condensationComplete h.2⟩

section Summands
variable {M : BraidedModCat.{v,u} k C} {D : ι → ModCat.{v,u} k C}
  (q : DirectSum D M.base)

/-- The composite through a summand is local as a subobject of the identity. -/
theorem preserves_summand (i : ι) : preserves M M (q.π i ≫ q.ι₀ i) := by
  let r : Retract ((𝟙 M.base ≫ q.π i) ≫ q.ι₀ i) (𝟙 M.base) :=
    ⟨q.componentInclusion _ i, q.componentProjection _ i, q.componentInclusion_projection _ i⟩
  let : IsSplitMono r.i := ⟨⟨⟨r.r, r.retract⟩⟩⟩
  exact preserves_of_iso ((Bicategory.leftUnitor (q.π i)).symm ▷ᵢ q.ι₀ i)
    ((preserves M M).prop_of_mono r.i (preserves_id M))

def ontoSummand (i : ι) : Condensation M.base (D i) :=
  ⟨q.π i, q.ι₀ i, Retract.ofIso (q.diagonal i).symm⟩

/-- The descended braided module category on a summand. -/
def summand (i : ι) : BraidedModCat.{v,u} k C :=
  descended (ontoSummand q i) (preserves_summand q i)

/-- A decomposition of the underlying module category lifts to a
decomposition with the original total holonomy. -/
def decompose [Fintype ι] : DirectSum (summand q) M :=
  liftDirectSum q (fun i => preserves_forward (ontoSummand q i) (preserves_summand q i))
    (fun i => preserves_return (ontoSummand q i) (preserves_summand q i))

end Summands

theorem hasSimpleDecompositions (h : HasSimpleDecompositions (ModCat.{v,u} k C)) :
    HasSimpleDecompositions (BraidedModCat.{v,u} k C) := by
  intro M
  obtain ⟨n,D,s,⟨q⟩⟩ := h M.base
  exact ⟨n, summand q, fun i => (simpleObject_iff _).mpr (s i), ⟨decompose q⟩⟩

end CatLib.TwoCategory.TwoVect.BraidedModCat
