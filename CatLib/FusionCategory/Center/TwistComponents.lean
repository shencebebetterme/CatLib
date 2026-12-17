/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:26:44 +08:00
-/
module

public import CatLib.FusionCategory.Center.TraceUnit
public import CatLib.TensorCategory.Pivotal.SimpleDimension

/-! # Computing a central twist on simple summands

Suppose L is simple with pivotal dimension one and Z is central. If crossing
the copy i : L → Z with L gives a copy j on the right, then θ_Z i = j.
This tests the categorical twist without making choices of duality coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C]
section
variable [MonoidalCategory C] [RightRigidCategory C]

set_option maxHeartbeats 1000000 in
/-- Sliding i through the cup for L and then contracting against q recovers
i ≫ q. The crossing with the first leg changes i into j. -/
theorem halfBraiding_component_closure (Z : Center C) {L : C}
    (i j : L ⟶ Z.1) (cross : i ▷ L ≫ (Z.2.β L).hom = L ◁ j) (q : Z.1 ⟶ L) :
    (ρ_ L).inv ≫ L ◁ (η_ L (Lᘁ : C) ≫ j ▷ (Lᘁ : C) ≫ (Z.2.β (Lᘁ : C)).hom ≫
      (Lᘁ : C) ◁ q ≫ ε_ L (Lᘁ : C)) ≫ (ρ_ L).hom = i ≫ q := by
  let T := (Lᘁ : C)
  let cup := η_ L T
  let cap := ε_ L T
  have slide := Z.2.naturality cup
  rw [halfBraiding_unit Z] at slide
  calc
    _ = 𝟙 L ⊗≫ L ◁ cup ⊗≫ (i ▷ L ≫ (Z.2.β L).hom) ▷ T ⊗≫
        L ◁ (Z.2.β T).hom ⊗≫ (L ⊗ T) ◁ q ⊗≫ L ◁ cap ⊗≫ 𝟙 L := by
      rw [cross]
      dsimp only [cup, cap, T]
      monoidal
    _ = 𝟙 L ⊗≫ (L ◁ cup ≫ i ▷ (L ⊗ T)) ⊗≫ (Z.2.β (L ⊗ T)).hom ⊗≫
        (L ⊗ T) ◁ q ⊗≫ L ◁ cap ⊗≫ 𝟙 L := by rw [Z.2.monoidal]; monoidal
    _ = i ⊗≫ (Z.1 ◁ cup ≫ (Z.2.β (L ⊗ T)).hom) ⊗≫ (L ⊗ T) ◁ q ⊗≫
        L ◁ cap ⊗≫ 𝟙 L := by rw [whisker_exchange]; monoidal
    _ = i ⊗≫ (cup ▷ Z.1 ≫ (L ⊗ T) ◁ q) ⊗≫ L ◁ cap ⊗≫ 𝟙 L := by rw [slide]; monoidal
    _ = (i ≫ q) ⊗≫ (cup ▷ L ⊗≫ L ◁ cap) ⊗≫ 𝟙 L := by rw [← whisker_exchange]; monoidal
    _ = _ := by dsimp only [cup,cap]; rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- Contracting the Drinfeld map against the double dual of q : Z → L
amounts to crossing Z with Lᘁ and evaluating q. -/
theorem centerDrinfeld_evaluation_map (Z : Center C) {L : C} (q : Z.1 ⟶ L) :
    (centerDrinfeld Z ≫ (doubleDual C).map q) ▷ (Lᘁ : C) ≫ ε_ (Lᘁ : C) ((Lᘁ : C)ᘁ : C) =
      (Z.2.β (Lᘁ : C)).hom ≫ (Lᘁ : C) ◁ q ≫ ε_ L (Lᘁ : C) := by
  change (centerDrinfeld Z ≫ (qᘁ)ᘁ) ▷ (Lᘁ : C) ≫ _ = _
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc (centerDrinfeld Z) (qᘁ), centerDrinfeld_evaluation,
    Z.2.naturality_assoc, rightAdjointMate_comp_evaluation]

end

attribute [local instance] Abelian.hasFiniteBiproducts

/-- On a finite sum of simples, maps out of a fixed simple L are detected by
composing with all maps back to L. -/
theorem simple_source_ext [Abelian C] {X L : C} [Simple L] (ss : IsFiniteSemisimple X)
    {f g : L ⟶ X} (h : ∀ q : X ⟶ L, f ≫ q = g ≫ q) : f = g := by
  classical
  obtain ⟨n, V, s, ⟨e⟩⟩ := ss
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro a
  have := s a
  let q := e.hom ≫ biproduct.π V a
  rw [Category.assoc, Category.assoc]
  by_cases t : Nonempty (L ≅ V a)
  · obtain ⟨d⟩ := t
    apply (cancel_mono d.inv).mp
    simpa only [q,Category.assoc] using h (q ≫ d.inv)
  · have zero (v : L ⟶ V a) : v = 0 := by
      by_contra ne
      have := isIso_of_hom_simple ne
      exact t ⟨asIso v⟩
    exact (zero _).trans (zero _).symm

variable (k : Type*) [Field k] [IsAlgClosed k] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]
  (p : PivotalStructure C) {L : C} [Simple L]

/-- When dim_p(L) = 1, the pivotal trace of each scalar endomorphism of L
acts on L by the original endomorphism. -/
theorem simple_trace_action (dim : pivotalDimension k p L = 1) (f : L ⟶ L) :
    (ρ_ L).inv ≫ L ◁ (leftQuantumTrace (f ≫ p.iso.hom.app L)).asHom ≫ (ρ_ L).hom = f := by
  obtain ⟨a,rfl⟩ := endomorphism_simple_eq_smul_id k f
  have scal : leftQuantumTrace ((a • 𝟙 L) ≫ p.iso.hom.app L) =
      algebraMap k (End (𝟙_ C)) a := by
    apply (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.injective
    change quantumDimensionLinear k L ((a • 𝟙 L) ≫ p.iso.hom.app L) =
      (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
        (TensorCategory.unitEndEquiv (k := k) (C := C) a)
    rw [AlgEquiv.symm_apply_apply,Linear.smul_comp, Category.id_comp,map_smul]
    change a • pivotalDimension k p L = a
    rw [dim,smul_eq_mul,mul_one]
  rw [scal, Algebra.algebraMap_eq_smul_one]
  change (ρ_ L).inv ≫ L ◁ (a • 𝟙 (𝟙_ C)) ≫ (ρ_ L).hom = _
  simp [Linear.comp_smul, Linear.smul_comp]

/-- For a dimension-one simple L, crossing Z with L computes the twist on
Hom(L,Z). Explicitly, (i ⊗ id_L) ≫ β_L = id_L ⊗ j implies i ≫ θ_Z = j. -/
theorem twist_on_simple_component (t : BraidingTwist (Center C))
    (ht : CenterTwistInducedBy p t) (dim : pivotalDimension k p L = 1)
    (Z : Center C) (i j : L ⟶ Z.1) (cross : i ▷ L ≫ (Z.2.β L).hom = L ◁ j) :
    i ≫ (t.θ.hom.app Z).f = j := by
  let e := (Center.forget C).mapIso (t.θ.app Z)
  let f : L ⟶ Z.1 := j ≫ e.inv
  have undo : f ≫ (t.θ.hom.app Z).f = j := by
    change (j ≫ e.inv) ≫ e.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  suffices i = f by rw [this,undo]
  apply simple_source_ext (IsMultifusionCategory.semisimple (k := k) Z.1)
  intro q
  have eq : (f ≫ q) ≫ p.iso.hom.app L = j ≫ centerDrinfeld Z ≫ (doubleDual C).map q := by
    have nat : q ≫ p.iso.hom.app L = p.iso.hom.app Z.1 ≫ (doubleDual C).map q :=
      p.iso.hom.naturality q
    rw [Category.assoc f,nat,← ht Z,Category.assoc (t.θ.hom.app Z).f,← Category.assoc f,undo]
  rw [← simple_trace_action k p dim (f ≫ q), eq]
  change _ = (ρ_ L).inv ≫ L ◁ (η_ L (Lᘁ : C) ≫
    (j ≫ centerDrinfeld Z ≫ (doubleDual C).map q) ▷ (Lᘁ : C) ≫ ε_ (Lᘁ : C) ((Lᘁ : C)ᘁ : C)) ≫
    (ρ_ L).hom
  rw [comp_whiskerRight j, Category.assoc, centerDrinfeld_evaluation_map]
  exact (halfBraiding_component_closure Z i j cross q).symm

end CatLib.FusionCenter
