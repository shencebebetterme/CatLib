/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Sphericalization.SphericalDescent
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Tactic.Module

/-! # Signed fusion multiplicities in the sphericalization

Normalized isomorphisms on X and Y induce a linear involution on Hom(X,Y).
Its positive eigenspace consists of the maps of lifts. Its negative eigenspace
is the other sign. Their dimensions add to the original fusion multiplicity.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib
namespace CatLib

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section Channels

variable {δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C} {X Y : C}
    (s : NormalizedLift X (δ.app X)) (t : NormalizedLift Y (δ.app Y))

/-- Transporting the double dual of a map along the two lift isomorphisms. -/
def channelOperator : Module.End ℂ (X ⟶ Y) where
  toFun a := s.1.hom ≫ (doubleDual C).map a ≫ t.1.inv
  map_add' a b := by
    have hadd {A B : C} (f g : A ⟶ B) : (f + g)ᘁ = fᘁ + gᘁ := by
      simp [rightAdjointMate, Preadditive.add_comp, Preadditive.comp_add]
    have hab : (doubleDual C).map (a + b) = (doubleDual C).map a + (doubleDual C).map b :=
      (congrArg rightAdjointMate (hadd a b)).trans (hadd _ _)
    simp [hab]
  map_smul' z a := by simp [doubleDual_map_smul]

theorem channelOperator_involutive : Function.Involutive (channelOperator s t) := by
  intro a
  let F := doubleDual C
  change s.1.hom ≫ F.map (s.1.hom ≫ F.map a ≫ t.1.inv) ≫ t.1.inv = a
  have hinv : F.map t.1.inv ≫ t.1.inv = δ.inv.app Y := by
    apply (cancel_epi (δ.hom.app Y)).mp
    change δ.hom.app Y ≫ F.map t.1.inv ≫ t.1.inv = (δ.app Y).hom ≫ (δ.app Y).inv
    rw [Iso.hom_inv_id, ← show t.1.hom ≫ F.map t.1.hom = δ.hom.app Y from t.2,
      Category.assoc, ← Category.assoc (F.map t.1.hom), ← F.map_comp, Iso.hom_inv_id]
    simp
  have hn : δ.hom.app X ≫ F.map (F.map a) = a ≫ δ.hom.app Y := (δ.hom.naturality a).symm
  simp only [F.map_comp, Category.assoc]
  rw [← Category.assoc s.1.hom, show s.1.hom ≫ F.map s.1.hom = δ.hom.app X from s.2,
    ← Category.assoc, hn, Category.assoc, hinv]
  simp

/-- An eigenvector of sign +1 is exactly a map of the two normalized lifts. -/
theorem mem_positive_channels (a : X ⟶ Y) :
    a ∈ (channelOperator s t).eigenspace 1 ↔ a ≫ t.1.hom = s.1.hom ≫ (doubleDual C).map a := by
  rw [Module.End.mem_eigenspace_iff, one_smul]
  change s.1.hom ≫ (doubleDual C).map a ≫ t.1.inv = a ↔ _
  rw [← Category.assoc, Iso.comp_inv_eq]
  exact eq_comm

end Channels

/-- The sign subspaces are complementary; the projections are (1+T)/2 and (1−T)/2. -/
theorem signed_eigenspaces_isCompl {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (h : Function.Involutive T) :
    IsCompl (T.eigenspace 1) (T.eigenspace (-1)) := by
  refine ⟨T.disjoint_genEigenspace (by norm_num : (1 : ℂ) ≠ -1) 1 1, ?_⟩
  apply codisjoint_iff_le_sup.mpr
  intro x _
  apply Submodule.mem_sup.mpr
  refine ⟨(2 : ℂ)⁻¹ • (x + T x), ?_, (2 : ℂ)⁻¹ • (x - T x), ?_, ?_⟩
  · simp [h x, add_comm]
  · simp [h x]
  · module

/-- The multiplicities of the two signs add to the dimension of the underlying channel. -/
theorem signed_multiplicities_add {δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C} {X Y : C}
    [FiniteDimensional ℂ (X ⟶ Y)] (s : NormalizedLift X (δ.app X)) (t : NormalizedLift Y (δ.app Y)) :
    Module.finrank ℂ ((channelOperator s t).eigenspace 1) +
      Module.finrank ℂ ((channelOperator s t).eigenspace (-1)) = Module.finrank ℂ (X ⟶ Y) :=
  Submodule.finrank_add_eq_of_isCompl (signed_eigenspaces_isCompl _ (channelOperator_involutive s t))

/-- A monoidal fourth-duality isomorphism uses the comparison for the composite of
the double-dual functor with itself. -/
def FourthDualTensorCompatible (δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C) : Prop :=
  ∀ X Y, δ.hom.app (X ⊗ Y) = (δ.hom.app X ⊗ₘ δ.hom.app Y) ≫
    (doubleDualTensor ((doubleDual C).obj X) ((doubleDual C).obj Y)).hom ≫
      (doubleDual C).map (doubleDualTensor X Y).hom

/-- The tensor product of normalized lifts is normalized for a monoidal fourth duality. -/
def NormalizedLift.tensor {δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C}
    (hδ : FourthDualTensorCompatible δ) {X Y : C}
    (s : NormalizedLift X (δ.app X)) (t : NormalizedLift Y (δ.app Y)) :
    NormalizedLift (X ⊗ Y) (δ.app (X ⊗ Y)) := by
  refine ⟨(s.1 ⊗ᵢ t.1) ≪≫ doubleDualTensor X Y, ?_⟩
  change (((s.1.hom ⊗ₘ t.1.hom) ≫ _) ≫ (doubleDual C).map ((s.1.hom ⊗ₘ t.1.hom) ≫ _)) =
    δ.hom.app (X ⊗ Y)
  rw [hδ, Category.assoc, CategoryTheory.Functor.map_comp, ← Category.assoc (doubleDualTensor X Y).hom,
    ← doubleDualTensor_natural, Category.assoc, ← Category.assoc (s.1.hom ⊗ₘ t.1.hom),
    tensorHom_comp_tensorHom, s.2, t.2]
  rfl

/-- If every negative channel has multiplicity zero, the selected simple lifts extend
to a pivotal structure on the entire category. -/
theorem pivotal_of_vanishing_negative_channels {D : Type*} [Category* D] [Abelian D]
    [Linear ℂ D] [MonoidalCategory D] [RigidCategory D] [MonoidalPreadditive D]
    [IsFusionCategory ℂ D]
    (δ : 𝟭 D ≅ doubleDual D ⋙ doubleDual D) (hδ : FourthDualTensorCompatible δ)
    (s : ∀ i : SimpleClass D, NormalizedLift i.rep (δ.app i.rep))
    (hz : ∀ i j l, Module.finrank ℂ ((channelOperator (s l)
      ((s i).tensor hδ (s j))).eigenspace (-1)) = 0) :
    ∃ p : PivotalStructure D, (∀ i, p.iso.hom.app i.rep = (s i).1.hom) := by
  obtain ⟨p, hp, _⟩ := pivotal_of_simple_tensor_channels δ s (fun i j l a => by
    let t := (s i).tensor hδ (s j)
    let T := channelOperator (s l) t
    have dim := signed_multiplicities_add (s l) t
    have hn : Module.finrank ℂ (T.eigenspace (-1)) = 0 := hz i j l
    have hdim : Module.finrank ℂ (T.eigenspace 1) = Module.finrank ℂ (l.rep ⟶ i.rep ⊗ j.rep) := by
      change Module.finrank ℂ (T.eigenspace 1) + _ = _ at dim
      exact (Nat.add_zero _).symm.trans ((congrArg (Module.finrank ℂ (T.eigenspace 1) + ·) hn).symm.trans dim)
    have hall : T.eigenspace 1 = ⊤ := Submodule.eq_top_of_finrank_eq hdim
    have ha : a ∈ T.eigenspace 1 := hall ▸ Submodule.mem_top
    exact (mem_positive_channels (s l) t a).mp ha)
  exact ⟨p, hp⟩

end CatLib
