/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:35:20 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.TraceQuotient
public import CatLib.TensorCategory.Pivotal.PairedTrace
public import CatLib.TensorCategory.Pivotal.Trace
public import CatLib.TensorCategory.Ribbon.NegligibleMorphisms
public import CatLib.TensorCategory.Ribbon.RibbonPivotal

/-! # The tensor ideal of negligible maps

Barrett–Westbury, *Spherical categories*, Theorem 2.9, and
Etingof–Ostrik, *On semisimplification of tensor categories*, Lemmas 2.2–2.3.
First close the extra strand. On the left we change the side of the
remaining closure using sphericity. No semisimplicity is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false

namespace PivotalStructure
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  (p : PivotalStructure C) {X Y Z : C}

/-- Testing a right whisker against `g` reduces to testing `f` against the
partial closure of `g` over `Z`. -/
theorem leftTrace_whiskerRight (f : X ⟶ Y) (g : Y ⊗ Z ⟶ X ⊗ Z) :
    ∃ h : Y ⟶ X, p.leftTrace (f ▷ Z ≫ g) = p.leftTrace (f ≫ h) := by
  let u := η_ Z (Zᘁ)
  let v := bidualCap (X := Z) (p.iso.app Z)
  refine ⟨𝟙 Y ⊗≫ Y ◁ u ⊗≫ g ▷ (Zᘁ : C) ⊗≫ X ◁ v ⊗≫ 𝟙 X, ?_⟩
  have e : p.leftTrace (f ▷ Z ≫ g) = p.leftTrace (partialTraceRight u v (f ▷ Z ≫ g)) :=
    (pivotalTrace_close_right p _).trans (leftQuantumTrace_eq_closure (p.iso.app X) _).symm
  rw [e]
  apply congrArg (fun a : X ⟶ X => p.leftTrace a)
  calc
    _ = 𝟙 X ⊗≫ (X ◁ u ≫ f ▷ (Z ⊗ (Zᘁ : C))) ⊗≫ g ▷ (Zᘁ : C) ⊗≫
        X ◁ v ⊗≫ 𝟙 X := by dsimp only [partialTraceRight]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- With a spherical pivot, testing a left whisker against `g` reduces to
testing `f` against a map obtained by closing the left `Z` strand. -/
theorem leftTrace_whiskerLeft (hs : p.IsTraceSpherical) (f : X ⟶ Y) (g : Z ⊗ Y ⟶ Z ⊗ X) :
    ∃ h : Y ⟶ X, p.leftTrace (Z ◁ f ≫ g) = p.leftTrace (f ≫ h) := by
  let u := bidualCup (X := Z) (p.iso.app Z)
  let v := ε_ Z (Zᘁ)
  let m := Z ◁ f ≫ g
  let a := η_ X (Xᘁ)
  let b := bidualCap (X := X) (p.iso.app X)
  have e : p.leftTrace m = p.leftTrace (partialTraceLeft u v m) := by
    have h : p.leftTrace m = p.leftTrace (partialTraceRight a b m) :=
      (pivotalTrace_close_right p m).trans (leftQuantumTrace_eq_closure (p.iso.app Z) _).symm
    rw [h, hs]
    exact (partialTrace_interchange u v a b m).trans
      (leftQuantumTrace_eq_closure (p.iso.app X) _).symm
  refine ⟨𝟙 Y ⊗≫ u ▷ Y ⊗≫ (Zᘁ : C) ◁ g ⊗≫ v ▷ X ⊗≫ 𝟙 X, ?_⟩
  rw [e]
  apply congrArg (fun a : X ⟶ X => p.leftTrace a)
  calc
    _ = 𝟙 X ⊗≫ (u ▷ X ≫ ((Zᘁ : C) ⊗ Z) ◁ f) ⊗≫ (Zᘁ : C) ◁ g ⊗≫ v ▷ X ⊗≫ 𝟙 X := by
      dsimp only [partialTraceLeft, m]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The pivotal trace `f ↦ tr (f ≫ p_X)` takes values in the endomorphisms
of the tensor unit, even when that unit is not simple. -/
def cyclicTrace : CyclicTrace k C (𝟙_ C ⟶ 𝟙_ C) where
  tr X := {
    toFun := fun f => p.leftTrace f
    map_add' := by
      intros
      simp [leftTrace, pivotalEndTrace, leftQuantumTrace, Preadditive.add_comp, Preadditive.comp_add]
    map_smul' := by
      intros
      simp [leftTrace, pivotalEndTrace, leftQuantumTrace, Linear.smul_comp, Linear.comp_smul] }
  cyclic := pivotalEndTrace_cyclic p

/-- A negligible `f` stays negligible in `f ⊗ₘ g` for any pivot. -/
theorem radical_tensor {W : C} {f : X ⟶ Y} (hf : f ∈ (p.cyclicTrace k).radical X Y)
    (g : Z ⟶ W) : f ⊗ₘ g ∈ (p.cyclicTrace k).radical (X ⊗ Z) (Y ⊗ W) := by
  intro a
  rw [tensorHom_def, Category.assoc]
  obtain ⟨h,eq⟩ := p.leftTrace_whiskerRight f (Y ◁ g ≫ a)
  exact eq.trans (hf h)

/-- A spherical pivot makes the trace radical a two-sided tensor ideal:
`g ⊗ₘ f` is negligible for any `g` whenever `f` is. -/
theorem tensor_radical (hs : p.IsTraceSpherical) {W : C} (g : Z ⟶ W) {f : X ⟶ Y}
    (hf : f ∈ (p.cyclicTrace k).radical X Y) :
    g ⊗ₘ f ∈ (p.cyclicTrace k).radical (Z ⊗ X) (W ⊗ Y) := by
  intro a
  rw [tensorHom_def', Category.assoc]
  obtain ⟨h,eq⟩ := p.leftTrace_whiskerLeft hs f (g ▷ Y ≫ a)
  exact eq.trans (hf h)

end PivotalStructure

section Ribbon
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (r : RibbonStructure C)

/-- For a ribbon structure the pivotal trace radical is exactly the
existing negligible ideal `∀ g, r.trace (f ≫ g) = 0`. -/
theorem negligible_iff_radical {X Y : C} (f : X ⟶ Y) :
    NegligibleMorphism r f ↔ f ∈ (r.toBraidingTwist.toPivotal.cyclicTrace k).radical X Y :=
  Iff.rfl

variable [IsAlgClosed k] [LocallyFinite k C]
include k in
/-- The matrix criterion for a morphism `f` between sums of indecomposables.
Every component `ι i ≫ f ≫ π j` must be a nonisomorphism or have a target
of dimension zero. -/
theorem negligible_iff_entries {I J : Type*} [Fintype I] [Fintype J]
    {A : I → C} {B : J → C} [Limits.HasBiproduct A] [Limits.HasBiproduct B]
    (dA : ∀ i, Indecomposable (A i)) (dB : ∀ j, Indecomposable (B j))
    (f : (⨁ A) ⟶ ⨁ B) :
    NegligibleMorphism r f ↔ ∀ i j, (r.trace (𝟙 (B j))).asHom = 0 ∨
      ¬ IsIso (Limits.biproduct.ι A i ≫ f ≫ Limits.biproduct.π B j) := by
  let t := r.toBraidingTwist.toPivotal.cyclicTrace k
  rw [negligible_iff_radical k, t.mem_radical_iff_components
    (Limits.biproduct.ι A) (Limits.biproduct.π A) Limits.biproduct.total
    (Limits.biproduct.ι B) (Limits.biproduct.π B) Limits.biproduct.total]
  exact forall_congr' fun i => forall_congr' fun j => t.mem_radical_iff (dA i)
    (LocallyFinite.finite_length (k := k) _) (dB j) _

end Ribbon
end CatLib
