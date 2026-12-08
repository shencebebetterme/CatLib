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

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]
attribute [local instance] Abelian.hasFiniteBiproducts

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

/-- Moving a lift between two simple test maps writes its left and right
quantum trace pairings as ordinary scalar matrix coefficients. -/
theorem balanced_ratio (p : 𝟭 C ≅ doubleDual C)
    (hp : ∀ i : SimpleClass C, quantumDimension k (p.app i.rep).hom =
      quantumDimension k (X := (i.repᘁ : C)) (rightAdjointMate (p.app i.rep).inv))
    {W : C} (t : W ≅ (doubleDual C).obj W)
    (ht : ∀ f : W ⟶ W, leftQuantumTrace (f ≫ t.hom) =
      leftQuantumTrace (rightAdjointMate f ≫ rightAdjointMate t.inv)) :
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
  have tr' : leftQuantumTrace (a ≫ t.hom ≫ F.map b) =
      leftQuantumTrace (rightAdjointMate (F.map a ≫ t.inv ≫ b)) := by
    simpa only [F, doubleDual, comp_rightAdjointMate, Category.assoc] using tr
  rw [lc, rc] at tr'
  have hm : rightAdjointMate (d • s.inv) = d • rightAdjointMate s.inv := by simp [rightAdjointMate]
  rw [hm] at tr'
  have hsc := congrArg (TensorCategory.unitEndEquiv (C := C) (k := k)).symm tr'
  change (quantumDimensionLinear k S) (c • s.hom) =
    (quantumDimensionLinear k (Sᘁ : C)) (d • rightAdjointMate s.inv) at hsc
  rw [map_smul, map_smul] at hsc
  change c * quantumDimension k s.hom = d * quantumDimension k (X := (Sᘁ : C)) (rightAdjointMate s.inv) at hsc
  rw [← hp i] at hsc
  have hne : quantumDimension k s.hom ≠ 0 := by
    intro hz
    apply simple_leftQuantumTrace_ne_zero k S s
    exact (map_eq_zero_iff _ (TensorCategory.unitEndEquiv (C := C) (k := k)).symm.injective).mp hz
  have hcd := mul_right_cancel₀ hne hsc
  exact hc.symm.trans (hcd ▸ hd)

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
