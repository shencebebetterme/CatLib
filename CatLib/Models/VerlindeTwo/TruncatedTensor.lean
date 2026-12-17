/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:25:42 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Comparison
public import CatLib.Models.VerlindeTwo.QuotientPaths
public import CatLib.FusionCategory.FusionMultiplicity.VertexBiproduct

/-! # The truncated tensor product on the three generators

The comparison isomorphism takes each quantum Clebsch–Gordan
inclusion to its specified basis vertex. In particular its scalar
normalization is fixed at every allowed channel.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open CategoryTheory Limits MonoidalCategory TambaraYamagami
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
    (a b c : Weight)

local notation "N" => rules (ZMod 2)
local notation "R" => quantumRecoupling hq
local notation "P" => project hq
local notation "F" => Equivalence.functor (comparison hq)

abbrev V := (P).obj (alcove hq a)

def coordinates : (F).obj (V hq a) ≅ (R).simpleLine (label a) := by
  have h := comparisonSimple hq (label a)
  rw [simpleObject, weight_label] at h
  exact h

def outputs : {d // channel a b d} ↪ Label (ZMod 2) where
  toFun d := label d.val
  inj' _ _ e := Subtype.ext (by simpa using congrArg weight e)

theorem allowed (d : Label (ZMod 2)) :
    (N).allows (label a) (label b) d () ↔ d ∈ Set.range (outputs a b) := by
  rw [show d = label (weight d) by simp]
  simp only [rules, decide_eq_true_eq, ← channel_iff]
  refine ⟨fun h => ⟨⟨_,h⟩,rfl⟩, ?_⟩
  rintro ⟨x,hx⟩
  have e : x.val = weight d := by
    change label x.val = label (weight d) at hx
    simpa using congrArg weight hx
  exact e ▸ x.property

def imageDecomposition :
    (F).obj ((P).obj (pair hq a b)) ≅ ⨁ fun d : {d // channel a b d} =>
      (F).obj (V hq d.val) :=
  biproduct.uniqueUpToIso _ (isBilimitOfPreserves (F) (channelIsBilimit hq a b))

def lineDecomposition :
    (R).simpleLine (label a) ⊗ (R).simpleLine (label b) ≅
      ⨁ fun d : {d // channel a b d} => (R).simpleLine (label d.val) := by
  exact biproduct.uniqueUpToIso _ ((N).vertexIsBilimit k (label a) (label b)
    (outputs a b) (allowed a b))

/-- Coordinates of the tensor product computed from the two families of channels. -/
def pairCoordinates :
    (F).obj ((P).obj (pair hq a b)) ≅ (R).simpleLine (label a) ⊗ (R).simpleLine (label b) :=
  imageDecomposition hq a b ≪≫ biproduct.mapIso
    (fun d : {d // channel a b d} => coordinates hq d.val) ≪≫ (lineDecomposition hq a b).symm

/-- In the trace quotient, the product of two generators is the
image of the tensor product with its coproduct action. -/
def tensorPair : V hq a ⊗ V hq b ≅ (P).obj (pair hq a b) :=
  (F).preimageIso ((Functor.Monoidal.μIso (F) _ _).symm ≪≫
    (coordinates hq a ⊗ᵢ coordinates hq b) ≪≫ (pairCoordinates hq a b).symm)

theorem pairCoordinates_inclusion (h : channel a b c) :
    (F).map (channelInc hq a b c) ≫ (pairCoordinates hq a b).hom =
      (coordinates hq c).hom ≫ (R).vertex (label a) (label b) (label c) := by
  let i : {d // channel a b d} := ⟨c,h⟩
  have e : (F).map (channelInc hq a b c) ≫ (imageDecomposition hq a b).hom =
      biproduct.ι (fun d : {d // channel a b d} => (F).obj (V hq d.val)) i := by
    apply (cancel_mono (imageDecomposition hq a b).inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    symm
    exact biproduct.ι_desc (fun d : {d // channel a b d} =>
      (F).map (channelInc hq a b d.val)) i
  rw [pairCoordinates, Iso.trans_hom, ← Category.assoc, e, Iso.trans_hom,
    ← Category.assoc, biproduct.mapIso_hom, biproduct.ι_map, Category.assoc]
  exact congrArg ((coordinates hq c).hom ≫ ·)
    (biproduct.ι_desc (f := fun d : {d // channel a b d} => (R).simpleLine (label d.val))
      (fun d => (R).vertex (label a) (label b) (label d.val)) i)

end CatLib.VerlindeTwo.Summand
