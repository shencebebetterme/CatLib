/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.PairedTrace
public import CatLib.TensorCategory.Pivotal.SimpleDimension
public import CatLib.CategoryTheory.Abelian.SimpleComponents

/-! # Balanced traces and involutions on multiplicity spaces -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
attribute [local instance] Abelian.hasFiniteBiproducts

section MatrixEntries
variable [IsMultifusionCategory k C]

omit [IsAlgClosed k] in
include k in
/-- Maps into and out of the same simple object jointly test endomorphisms in
a split semisimple category. -/
private theorem same_simple_matrix_ext {W : C} {u v : W ⟶ W}
    (huv : ∀ (i : SimpleClass C) (a : i.rep ⟶ W) (b : W ⟶ i.rep), a ≫ u ≫ b = a ≫ v ≫ b) :
    u = v := by
  apply hom_ext_from_simple k
  intro i a
  obtain ⟨n, J, ⟨e⟩⟩ := exists_rep_decomposition k W
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro j
  by_cases hij : i = J j
  · subst i
    simpa only [Category.assoc] using huv (J j) a (e.hom ≫ biproduct.π _ j)
  · have zero (q : i.rep ⟶ (J j).rep) : q = 0 := by
      by_contra hq
      have : IsIso q := (isIso_iff_nonzero q).mpr hq
      apply hij
      simpa using SimpleClass.of_eq_iff.mpr ⟨asIso q⟩
    exact (zero _).trans (zero _).symm

end MatrixEntries

section Measured
variable [IsMultifusionCategory k C]

/-- Testing the left and right traces against any linear functional which
separates the simple traces suffices to identify the two ratios. -/
theorem balanced_ratio_of_functional (l : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k)
    (p : 𝟭 C ≅ doubleDual C)
    (hp : ∀ i : SimpleClass C, l (leftQuantumTrace (p.app i.rep).hom).asHom ≠ 0 ∧
      l (leftQuantumTrace (p.app i.rep).hom).asHom = l (leftQuantumTrace (rightAdjointMate (p.app i.rep).inv)).asHom)
    {W : C} (t : W ≅ (doubleDual C).obj W)
    (ht : ∀ f : W ⟶ W, l (leftQuantumTrace (f ≫ t.hom)).asHom =
      l (leftQuantumTrace (rightAdjointMate f ≫ rightAdjointMate t.inv)).asHom) :
    t.hom ≫ (p.app W).inv = (p.app W).hom ≫ t.inv := by
  let F := doubleDual C
  let u := t.hom ≫ (p.app W).inv
  let v := (p.app W).hom ≫ t.inv
  apply same_simple_matrix_ext k
  intro i a b
  let S := i.rep
  let s := p.app S
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (a ≫ u ≫ b)
  obtain ⟨d, hd⟩ := endomorphism_simple_eq_smul_id k (a ≫ v ≫ b)
  have natB : b ≫ s.hom = (p.app W).hom ≫ F.map b := p.hom.naturality b
  have natA : s.inv ≫ a = F.map a ≫ (p.app W).inv := (p.inv.naturality a).symm
  have lc : a ≫ t.hom ≫ F.map b = c • s.hom := by
    have hh := hc =≫ s.hom
    simpa [u, Category.assoc, natB, Linear.smul_comp] using hh.symm
  have rc : F.map a ≫ t.inv ≫ b = d • s.inv := by
    calc
      _ = ((s.inv ≫ a) ≫ (p.app W).hom) ≫ t.inv ≫ b := by
        rw [natA, Category.assoc (F.map a), (p.app W).inv_hom_id, Category.comp_id]
      _ = s.inv ≫ (a ≫ v ≫ b) := by simp [v]
      _ = _ := by
        rw [← hd, Linear.comp_smul]
        exact congrArg (d • ·) (Category.comp_id s.inv)
  have tr := ht (b ≫ a)
  rw [Category.assoc, leftQuantumTrace_cyclic b, comp_rightAdjointMate, Category.assoc (aᘁ),
    leftQuantumTrace_cyclic (aᘁ)] at tr
  have tr' : l (leftQuantumTrace (a ≫ t.hom ≫ F.map b)).asHom =
      l (leftQuantumTrace (rightAdjointMate (F.map a ≫ t.inv ≫ b))).asHom := by
    simpa only [F, doubleDual, comp_rightAdjointMate, Category.assoc] using tr
  rw [lc, rc, show rightAdjointMate (d • s.inv) = d • rightAdjointMate s.inv by simp [rightAdjointMate]] at tr'
  have scal {Z : C} (z : Z ⟶ (doubleDual C).obj Z) (x : k) :
      l (leftQuantumTrace (x • z)).asHom = x * l (leftQuantumTrace z).asHom := by
    simp [leftQuantumTrace, Linear.smul_comp, Linear.comp_smul]
  rw [scal, scal, ← (hp i).2] at tr'
  exact hc.symm.trans ((mul_right_cancel₀ (hp i).1 tr') ▸ hd)

end Measured

variable [IsFusionCategory k C]

/-- Moving a lift between two simple test maps writes its left and right
quantum trace pairings as ordinary scalar matrix coefficients. -/
theorem balanced_ratio (p : 𝟭 C ≅ doubleDual C)
    (hp : ∀ i : SimpleClass C, quantumDimension k (p.app i.rep).hom =
      quantumDimension k (X := (i.repᘁ : C)) (rightAdjointMate (p.app i.rep).inv))
    {W : C} (t : W ≅ (doubleDual C).obj W)
    (ht : ∀ f : W ⟶ W, leftQuantumTrace (f ≫ t.hom) =
      leftQuantumTrace (rightAdjointMate f ≫ rightAdjointMate t.inv)) :
    t.hom ≫ (p.app W).inv = (p.app W).hom ≫ t.inv := by
  let l := (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.toLinearEquiv.toLinearMap.comp
    (End.linearEquiv (X := 𝟙_ C) (R := k)).symm.toLinearMap
  exact balanced_ratio_of_functional k l p (fun i =>
    ⟨simple_quantumDimension_ne_zero (X := i.rep) k (p.app i.rep), hp i⟩) t
    (fun f => congrArg (fun a : End (𝟙_ C) => l a.asHom) (ht f))

/-- A balanced lift has the same fourth-dual square as a natural comparison `p`
whose simple components have equal left and right dimensions. -/
theorem balanced_lift_square (p : 𝟭 C ≅ doubleDual C)
    (hp : ∀ i : SimpleClass C, quantumDimension k (p.app i.rep).hom =
      quantumDimension k (X := (i.repᘁ : C)) (rightAdjointMate (p.app i.rep).inv))
    {W : C} (t : W ≅ (doubleDual C).obj W)
    (ht : ∀ f : W ⟶ W, leftQuantumTrace (f ≫ t.hom) =
      leftQuantumTrace (rightAdjointMate f ≫ rightAdjointMate t.inv)) :
    t.hom ≫ (doubleDual C).map t.hom = (p.app W).hom ≫ (doubleDual C).map (p.app W).hom := by
  let F := doubleDual C
  let u := t.hom ≫ (p.app W).inv
  have h := balanced_ratio k p hp t ht
  have hu : u ≫ u = 𝟙 W := by
    calc
      _ = (t.hom ≫ (p.app W).inv) ≫ ((p.app W).hom ≫ t.inv) := congrArg (u ≫ ·) h
      _ = _ := by simp
  have nt : u ≫ (p.app W).hom = (p.app W).hom ≫ F.map u := p.hom.naturality u
  have eq : t.hom = u ≫ (p.app W).hom := by simp [u]
  change t.hom ≫ F.map t.hom = _
  rw [eq, F.map_comp, Category.assoc, ← Category.assoc (p.app W).hom, ← nt,
    ← Category.assoc u, ← Category.assoc u, hu, Category.id_comp]

end CatLib.FusionCenter
