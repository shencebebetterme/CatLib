/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:06:58 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.NormalizedTrace

/-! # The two traces of a natural double-dual comparison

The second trace in a squared norm is the cyclic trace on the dual
associated to the inverse-transpose comparison. Its value on any object
is the sum of its values on the simple constituents, with multiplicity.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- The cyclic functional given by the inverse-transpose double-dual comparison. -/
def dualComparisonTrace (p : 𝟭 C ≅ doubleDual C) (X : C) : (X ⟶ X) →ₗ[k] k where
  toFun f := quantumDimension k (fᘁ ≫ (p.inv.app X)ᘁ)
  map_add' f g := by
    change quantumDimensionLinear k _ ((f + g)ᘁ ≫ _) = _ + _
    rw [show (f+g)ᘁ = fᘁ + gᘁ from by simp [rightAdjointMate, Preadditive.comp_add, Preadditive.add_comp],
      Preadditive.add_comp, map_add]
    rfl
  map_smul' a f := by
    change quantumDimensionLinear k _ ((a • f)ᘁ ≫ _) = a • _
    rw [show (a • f)ᘁ = a • fᘁ from by simp [rightAdjointMate],
      Linear.smul_comp, map_smul]
    rfl

omit [IsAlgClosed k] in
theorem dualComparisonTrace_cyclic (p : 𝟭 C ≅ doubleDual C) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    dualComparisonTrace k p X (f ≫ g) = dualComparisonTrace k p Y (g ≫ f) := by
  change quantumDimension k ((f ≫ g)ᘁ ≫ _) = quantumDimension k ((g ≫ f)ᘁ ≫ _)
  have h : (p.inv.app X)ᘁ ≫ (doubleDual C).map (gᘁ) = gᘁ ≫ (p.inv.app Y)ᘁ := by
    have eq := congrArg (fun f => rightAdjointMate f) (p.inv.naturality g)
    simpa only [comp_rightAdjointMate, Functor.id_map, doubleDual] using eq
  unfold quantumDimension
  erw [comp_rightAdjointMate, Category.assoc, leftQuantumTrace_cyclic (rightAdjointMate g), Category.assoc, h,
    comp_rightAdjointMate, Category.assoc]
  simp only [rightAdjointMate, Category.assoc]
  rfl

omit [IsAlgClosed k] in
/-- A cyclic linear functional evaluates on an identity by summing over any
biproduct decomposition. -/
theorem cyclicTrace_decomposition (t : ∀ Y : C, (Y ⟶ Y) →ₗ[k] k)
    (cyc : ∀ {Y Z : C} (f : Y ⟶ Z) (g : Z ⟶ Y), t Y (f ≫ g) = t Z (g ≫ f))
    {ι : Type*} [Fintype ι] {X : C} {V : ι → C} (e : X ≅ ⨁ V) :
    t X (𝟙 X) = ∑ j, t (V j) (𝟙 _) := by
  let inc (i : ι) := biproduct.ι V i ≫ e.inv
  let pr (i : ι) := e.hom ≫ biproduct.π V i
  have total : ∑ i, pr i ≫ inc i = 𝟙 X := by
    simp only [pr, inc, Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π _ _)]
    rw [← Preadditive.sum_comp, biproduct.total]
    simp
  rw [← total, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cyc]
  simp [inc, pr]

theorem dualComparisonTrace_sum (p : 𝟭 C ≅ doubleDual C) [Fintype (SimpleClass C)] (X : C) :
    dualComparisonTrace k p X (𝟙 X) = ∑ i : SimpleClass C,
      (Module.finrank k (i.rep ⟶ X) : k) * dualComparisonTrace k p i.rep (𝟙 _) := by
  obtain ⟨n, v, ⟨e⟩⟩ := exists_rep_decomposition k X
  rw [cyclicTrace_decomposition k (dualComparisonTrace k p) (fun a b => dualComparisonTrace_cyclic k p a b) e]
  have w := sum_simple_weights k e (fun i => dualComparisonTrace k p i.rep (𝟙 _))
  rw [← w]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun i : SimpleClass C => dualComparisonTrace k p i.rep (𝟙 _)) (SimpleClass.of_rep (v j)).symm

omit [IsAlgClosed k] in
@[simp] theorem dualComparisonTrace_id (p : 𝟭 C ≅ doubleDual C) (X : C) :
    dualComparisonTrace k p X (𝟙 X) = quantumDimension k (rightAdjointMate (p.inv.app X)) := by
  change quantumDimension k ((𝟙 X)ᘁ ≫ _) = _
  rw [rightAdjointMate_id, Category.id_comp]

end CatLib.FusionCenter
