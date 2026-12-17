/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:31:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeligneAction
public import CatLib.TensorCategory.Center.FactorizationCriterion
public import CatLib.TensorCategory.Pivotal.PivotalTensor

/-! # Identifying the diagonal by the pivotal trace in the Deligne product

For the calculation in §8.2 of Hexagon 2612.01644v2 it suffices to compare
simple dimensions under the two inclusions. Cyclicity extends this to all
arrows in each factor, and the strong monoidal structure gives the product
formula for the trace of an exterior arrow.
-/

public section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter
open scoped TensorProduct CategoryTheory.Prod

universe l v
attribute [local instance] FusionCategory.reverseTensor

variable (k : Type l) [Field k] [IsAlgClosed k]
    {C E : Type*} [Category.{v} C] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k E]

/-- A linear functor preserving the dimensions of simple objects preserves
the pivotal trace of every endomorphism. -/
theorem comparisonTrace_map_of_simple_dimensions (p : PivotalStructure C)
    (q : PivotalStructure E) (F : C ⥤ E) [F.Additive] [F.Linear k]
    (hd : ∀ (X : C) [Simple X], pivotalDimension k q (F.obj X) = pivotalDimension k p X)
    {V : C} (f : V ⟶ V) :
    comparisonTrace k q.iso (F.obj V) (F.map f) = comparisonTrace k p.iso V f := by
  let t (Y : C) := (comparisonTrace k q.iso (F.obj Y)).comp (F.mapLinearMap k (X := Y) (Y := Y))
  apply (IsMultifusionCategory.semisimple (k := k) V).cyclic_trace_ext t (comparisonTrace k p.iso)
    (fun a b ↦ ?_) (fun a b ↦ comparisonTrace_cyclic k p.iso a b) (fun S _ ↦ ?_) f
  · change comparisonTrace k q.iso _ (F.map (a ≫ b)) = comparisonTrace k q.iso _ (F.map (b ≫ a))
    rw [F.map_comp, F.map_comp, comparisonTrace_cyclic]
  · change quantumDimension k (F.map (𝟙 S) ≫ _) = quantumDimension k (𝟙 S ≫ _)
    rw [F.map_id, Category.id_comp, Category.id_comp]
    exact hd S

omit [IsAlgClosed k] in
/-- The pivotal trace is multiplicative on tensor products of endomorphisms. -/
theorem comparisonTrace_tensor (q : PivotalStructure E) {X Y : E} (f : X ⟶ X) (g : Y ⟶ Y) :
    comparisonTrace k q.iso (X ⊗ Y) (f ⊗ₘ g) =
      comparisonTrace k q.iso X f * comparisonTrace k q.iso Y g := by
  change quantumDimension k ((f ⊗ₘ g) ≫ q.iso.hom.app (X ⊗ Y)) = _
  rw [q.tensor, ← Category.assoc, tensorHom_comp_tensorHom]
  exact quantumDimension_tensor k (f ≫ q.iso.hom.app X) (g ≫ q.iso.hom.app Y)

variable (T : DeligneTensorProduct.{v, max (v+1) l} k C Cᴹᵒᵖ E)
    [T.tensor.obj.Monoidal] (p : PivotalStructure C) (q : PivotalStructure E)
local notation "J" => T.tensor.obj

variable (hL : ∀ (X : C) [Simple X],
    pivotalDimension k q (T.tensor.obj.obj (X, 𝟙_ Cᴹᵒᵖ)) = pivotalDimension k p X)
    (hR : ∀ (Y : C) [Simple Y],
    pivotalDimension k q (T.tensor.obj.obj (𝟙_ C, mop Y)) = pivotalDimension k p Y)

include hL hR

/-- For a product pivot compatible on simple dimensions in the two factors,
the pivotal trace of `f ⊠ g` is `tr(f) * tr(g)`. -/
theorem deligneTrace_map {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    comparisonTrace k q.iso _ ((J).map (f ×ₘ g.mop)) =
      comparisonTrace k p.iso X f * comparisonTrace k p.iso Y g := by
  let L := Prod.sectL C (𝟙_ Cᴹᵒᵖ) ⋙ (J)
  let R := Prod.sectR (𝟙_ C) Cᴹᵒᵖ ⋙ (J)
  let : L.Additive := T.tensor.additiveLeft _
  let : R.Additive := T.tensor.additiveRight _
  let : L.Linear k := (T.tensor.property.1 _).2
  let : R.Linear k := (T.tensor.property.2 _).2
  let e : L.obj X ⊗ R.obj (mop Y) ≅ (J).obj (X, mop Y) :=
    (productFactorIso (J)).app (X, mop Y)
  have nat : (L.map f ⊗ₘ R.map g.mop) ≫ e.hom = e.hom ≫ (J).map (f ×ₘ g.mop) :=
    (productFactorIso (J)).hom.naturality (f ×ₘ g.mop)
  have eq : (J).map (f ×ₘ g.mop) = e.inv ≫ (L.map f ⊗ₘ R.map g.mop) ≫ e.hom := by
    rw [nat, e.inv_hom_id_assoc]
  rw [eq, comparisonTrace_cyclic k q.iso e.inv, Category.assoc, e.hom_inv_id,
    Category.comp_id, comparisonTrace_tensor]
  exact congrArg₂ (· * ·) (comparisonTrace_map_of_simple_dimensions k p q L hL f)
    (comparisonTrace_map_of_simple_dimensions k p q (mopFunctor C ⋙ R) hR g)

/-- The trace test in tensor coordinates is the actual pivotal trace after
precomposing by the exterior arrow `a ⊠ b`. -/
theorem deligneTrace_test {V : C} (t : (V ⟶ V) ⊗[k] (V ⟶ V)) (a b : V ⟶ V) :
    comparisonTrace k q.iso _ ((J).map (a ×ₘ b.mop) ≫ deligneHom k T V V V V t) =
      traceTest k p t a b := by
  induction t using TensorProduct.inductionOn with
  | tmul f g =>
    rw [deligneHom_tmul, ← Functor.map_comp, traceTest_tmul]
    exact deligneTrace_map k T p q hL hR (a ≫ f) (b ≫ g)
  | add _ _ h₁ h₂ =>
    rw [map_add, Preadditive.comp_add, map_add, h₁, h₂]
    simp only [traceTest, map_add, LinearMap.add_apply]

/-- The closing identity of §8.2 uniquely determines the diagonal among all
endomorphisms of the exterior square in the Deligne product. -/
theorem deligneTrace_iff {V : C} (D : k) (t : End ((J).obj (V, mop V))) :
    (∀ a b : V ⟶ V, comparisonTrace k q.iso _ ((J).map (a ×ₘ b.mop) ≫ t.asHom) =
      D * comparisonTrace k p.iso V (a ≫ b)) ↔ t = deligneDiagonal k T p V D := by
  obtain ⟨s, hs⟩ := (deligneHom k T V V V V).surjective t.asHom
  rw [End.ext_iff]
  change _ ↔ t.asHom = deligneHom k T V V V V (traceTensor k p V D)
  simp only [← hs, deligneTrace_test k T p q hL hR, (deligneHom k T V V V V).injective.eq_iff]
  exact traceTest_iff k p D s

end CatLib.Frobenius
