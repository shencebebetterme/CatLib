/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:21:38 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Trace

/-! # Sphericity in split semisimple categories

Cyclicity reduces a trace to its diagonal terms in a finite decomposition.
When simple endomorphisms are scalars, comparing the dimensions of a simple
and its dual suffices to compare all endomorphism traces.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib

set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

section RightRigid
variable [RightRigidCategory C]

/-- Closing the moving strand on the right is cyclic, including for maps
between distinct objects. -/
private theorem rightClosure_cyclic (p : PivotalStructure C) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    rotationCup p X ≫ (Xᘁ : C) ◁ (f ≫ g) ≫ ε_ X (Xᘁ : C) =
      rotationCup p Y ≫ (Yᘁ : C) ◁ (g ≫ f) ≫ ε_ Y (Yᘁ : C) := by
  calc
    _ = (rotationCup p X ≫ (Xᘁ : C) ◁ f) ≫ (Xᘁ : C) ◁ g ≫ ε_ X (Xᘁ : C) := by
      simp only [whiskerLeft_comp, Category.assoc]
    _ = rotationCup p Y ≫ fᘁ ▷ Y ≫ (Xᘁ : C) ◁ g ≫ ε_ X (Xᘁ : C) := by
      rw [← rotationCup_dinatural, Category.assoc]
    _ = _ := by rw [← whisker_exchange_assoc, rightAdjointMate_comp_evaluation, whiskerLeft_comp, Category.assoc]

section Additive
variable [Preadditive C] [MonoidalPreadditive C]

/-- The pivotal endomorphism trace preserves finite sums. -/
theorem pivotalEndTrace_sum {J : Type*} [Fintype J] (p : PivotalStructure C)
    {A : C} (f : J → (A ⟶ A)) : pivotalEndTrace p (∑ j, f j) = ∑ j, pivotalEndTrace p (f j) := by
  simp [pivotalEndTrace, leftQuantumTrace, Preadditive.sum_comp, Preadditive.comp_sum, sum_whiskerRight]

end Additive
end RightRigid

variable (k : Type*) [Field k] [Abelian C] [Linear k C] [RigidCategory C]
  [MonoidalPreadditive C] [IsMultifusionCategory k C]
attribute [local instance] Abelian.hasFiniteBiproducts
include k

/-- In a semisimple category it suffices to check the two traces on simple endomorphisms. -/
theorem PivotalStructure.isTraceSpherical_of_simples (p : PivotalStructure C)
    (onSimple : ∀ (V : C) [Simple V] (f : V ⟶ V), p.leftTrace f = p.rightTrace f) :
    p.IsTraceSpherical := by
  intro V f
  classical
  obtain ⟨n,S,hS,⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) V
  let (j : Fin n) : Simple (S j) := hS j
  let i (j : Fin n) := biproduct.ι S j ≫ e.inv
  let q (j : Fin n) := e.hom ≫ biproduct.π S j
  have total : ∑ j, q j ≫ i j = 𝟙 V := by
    simp only [i, q, Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π S _)]
    rw [← Preadditive.sum_comp, biproduct.total]
    simp
  have split : f = ∑ j, q j ≫ (i j ≫ f) := by
    simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp, total, Category.id_comp]
  change pivotalEndTrace p f = rotationCup p V ≫ (Vᘁ : C) ◁ f ≫ ε_ V (Vᘁ : C)
  rw [split]
  rw [pivotalEndTrace_sum, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pivotalEndTrace_cyclic, rightClosure_cyclic p (q j) (i j ≫ f)]
  exact onSimple (S j) _

/-- For a split multifusion category the dimension criterion on duals implies
trace sphericity. The explicit splitting hypothesis works over an arbitrary field. -/
theorem PivotalStructure.isTraceSpherical_of_split (p : PivotalStructure C)
    (split : ∀ (V : C) [Simple V] (f : V ⟶ V), ∃ s : k, s • 𝟙 V = f)
    (h : p.IsSpherical) : p.IsTraceSpherical := by
  apply p.isTraceSpherical_of_simples k
  intro V _ f
  obtain ⟨s, rfl⟩ := split V f
  have dim : p.leftTrace (𝟙 V) = p.rightTrace (𝟙 V) := by
    simpa only [PivotalStructure.leftTrace_id, PivotalStructure.rightTrace_id]
      using congrArg End.asHom (h V)
  simpa [leftTrace, pivotalEndTrace, leftQuantumTrace, rightTrace, Linear.smul_comp, Linear.comp_smul]
    using congrArg (s • ·) dim

/-- Over an algebraically closed field, Schur's lemma gives the splitting
needed to pass from equality of dimensions to equality of traces. -/
theorem PivotalStructure.isTraceSpherical_of_isSpherical [IsAlgClosed k]
    (p : PivotalStructure C) (h : p.IsSpherical) : p.IsTraceSpherical :=
  p.isTraceSpherical_of_split k (fun _ _ f => endomorphism_simple_eq_smul_id k f) h

/-- The trace and dimension criteria for sphericity are equivalent in a multifusion
category over an algebraically closed field. -/
theorem PivotalStructure.isTraceSpherical_iff_isSpherical [IsAlgClosed k]
    (p : PivotalStructure C) : p.IsTraceSpherical ↔ p.IsSpherical :=
  ⟨fun h => h.isSpherical, p.isTraceSpherical_of_isSpherical k⟩

end CatLib
