/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.Balancing
public import CatLib.TensorCategory.Pivotal.SimpleTrace
public import CatLib.CategoryTheory.Abelian.SimpleComponents
public import CatLib.TensorCategory.Pivotal.PairMultiplicity

/-! # The twist of a spherical braided fusion category commutes with duality

Removing the twist from a closed ribbon gives the same scalar on an object
and on its dual. On a simple object that scalar is nonzero. Sphericity then
identifies the two twist scalars, and semisimplicity extends this to all objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory CatLib
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

/-- Close the untwisted Drinfeld map using any right dual of the object. -/
theorem drinfeld_trace_pairing {X Y : C} (a : ExactPairing X Y) :
    (leftQuantumTrace (drinfeldIso X).hom).asHom = a.coevaluation' ≫ (β_ X Y).hom ≫ a.evaluation' := by
  let q : ExactPairing X (Xᘁ : C) := inferInstance
  let e := rightDualIso a q
  have cup : a.coevaluation' ≫ X ◁ e.hom = η_ X (Xᘁ : C) := rightDualIso_coevaluation a q
  have cap : e.hom ▷ X ≫ ε_ X (Xᘁ : C) = a.evaluation' := rightDualIso_evaluation a q
  change η_ X (Xᘁ) ≫ _ ▷ _ ≫ _ = _
  rw [drinfeldIso_evaluation, ← cup, Category.assoc, braiding_naturality_right_assoc X e.hom, cap]

/-- The untwisted Drinfeld closure is invariant under passing to a right dual. -/
theorem drinfeld_trace_dual (X : C) :
    leftQuantumTrace (drinfeldIso (Xᘁ : C)).hom = leftQuantumTrace (drinfeldIso X).hom := by
  apply End.ext
  rw [drinfeld_trace_pairing (exactPairing_swap X (Xᘁ : C)),
    drinfeld_trace_pairing (inferInstance : ExactPairing X (Xᘁ : C))]
  change (η_ X (Xᘁ) ≫ (β_ (Xᘁ : C) X).inv) ≫ (β_ (Xᘁ : C) X).hom ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ) = _
  simp
  rfl

variable (k : Type*) [Field k] [IsAlgClosed k] [Abelian C] [Linear k C] [MonoidalPreadditive C]
  [IsFusionCategory k C]

include k in
private theorem spherical_twist_simple (p : PivotalStructure C) (h : p.IsSpherical)
    (t : 𝟭 C ≅ 𝟭 C) (hp : ∀ X, t.hom.app X ≫ (drinfeldIso X).hom = p.iso.hom.app X)
    (X : C) [Simple X] : (t.hom.app X)ᘁ = t.hom.app (Xᘁ : C) := by
  let : Simple (Xᘁ : C) := simple_rightDual k X
  obtain ⟨a, ha⟩ := endomorphism_simple_eq_smul_id k (show X ⟶ X from t.hom.app X)
  obtain ⟨b, hb⟩ := endomorphism_simple_eq_smul_id k (show (Xᘁ : C) ⟶ Xᘁ from t.hom.app (Xᘁ : C))
  have scl (Y : C) (c : k) (hc : t.hom.app Y = c • 𝟙 Y) :
      (p.dim Y).asHom = c • (leftQuantumTrace (drinfeldIso Y).hom).asHom := by
    change (leftQuantumTrace (p.iso.hom.app Y)).asHom = _
    rw [← hp, hc]
    simp [leftQuantumTrace, Linear.smul_comp, Linear.comp_smul]
  have eq := congrArg End.asHom (h X)
  rw [scl X a ha.symm, scl _ b hb.symm, drinfeld_trace_dual] at eq
  have nz : (leftQuantumTrace (drinfeldIso X).hom).asHom ≠ 0 :=
    fun e => simple_leftQuantumTrace_ne_zero k X (drinfeldIso X) (End.ext e)
  have ab : a = b := (smul_left_injective k nz) eq
  change a • 𝟙 X = t.hom.app X at ha
  change b • 𝟙 (Xᘁ : C) = t.hom.app (Xᘁ : C) at hb
  have hs : rightAdjointMate (b • 𝟙 X) = b • rightAdjointMate (𝟙 X) := by simp [rightAdjointMate]
  calc
    _ = rightAdjointMate (a • 𝟙 X) := congrArg rightAdjointMate ha.symm
    _ = b • 𝟙 (Xᘁ : C) := by rw [ab, hs, rightAdjointMate_id]
    _ = _ := hb

omit [BraidedCategory C] [Abelian C] [MonoidalPreadditive C] in
private theorem mate_injective (p : PivotalStructure C) {A B : C} {f g : A ⟶ B}
    (h : fᘁ = gᘁ) : f = g := by
  apply (cancel_mono (p.iso.hom.app B)).mp
  have nat (u : A ⟶ B) : u ≫ p.iso.hom.app B = p.iso.hom.app A ≫ (doubleDual C).map u := p.iso.hom.naturality u
  rw [nat f, nat g]
  exact congrArg (p.iso.hom.app A ≫ ·) (congrArg rightAdjointMate h)

include k in
/-- For a spherical pivot, the induced natural twist respects duals. -/
theorem twist_dual_of_spherical (p : PivotalStructure C) (h : p.IsSpherical)
    (t : 𝟭 C ≅ 𝟭 C) (hp : ∀ X, t.hom.app X ≫ (drinfeldIso X).hom = p.iso.hom.app X)
    (X : C) : (t.hom.app X)ᘁ = t.hom.app (Xᘁ : C) := by
  apply mate_injective p
  apply (cancel_epi (p.iso.hom.app X)).mp
  apply hom_ext_from_simple k
  intro i f
  have pn : f ≫ p.iso.hom.app X = p.iso.hom.app i.rep ≫ (doubleDual C).map f := p.iso.hom.naturality f
  have tn : f ≫ t.hom.app X = t.hom.app i.rep ≫ f := t.hom.naturality f
  have dn : fᘁ ≫ t.hom.app (i.repᘁ : C) = t.hom.app (Xᘁ : C) ≫ fᘁ := t.hom.naturality (fᘁ)
  have dn' := congrArg rightAdjointMate dn
  simp only [comp_rightAdjointMate] at dn'
  rw [← Category.assoc, ← Category.assoc, pn, Category.assoc, Category.assoc]
  apply congrArg (p.iso.hom.app i.rep ≫ ·)
  change (doubleDual C).map f ≫ (doubleDual C).map (t.hom.app X) = _
  rw [← Functor.map_comp, tn, Functor.map_comp]
  change (t.hom.app i.rep)ᘁᘁ ≫ _ = _
  rw [spherical_twist_simple k p h t hp i.rep]
  exact dn'

include k in
/-- A spherical pivotal structure on a braided fusion category gives a ribbon structure. -/
def ribbonOfSphericalPivot (p : PivotalStructure C) (h : p.IsSpherical) : RibbonStructure C where
  toBraidingTwist := pivotalBraidingTwist p
  ribbon := twist_dual_of_spherical k p h _ (by
    intro X
    change (p.iso.hom.app X ≫ (drinfeldIso X).inv) ≫ (drinfeldIso X).hom = _
    simp)

end CatLib.FusionCenter
