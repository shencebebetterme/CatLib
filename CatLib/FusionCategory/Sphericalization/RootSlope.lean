/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:07:42 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.RootFusion
public import CatLib.FusionCategory.Sphericalization.PivotDescent
public import CatLib.FusionCategory.Dimension.PivotalSlope

/-! # Pivotal dimensions on a cyclic root cover

Compute both traces after forgetting the lift. A pivotal component that
is `c` times the balanced comparison gives slope `c⁻²`. In particular the
canonical pivot has slope order dividing `N`.
-/

@[expose] public section
noncomputable section
namespace CatLib.RootCover

open CategoryTheory MonoidalCategory FusionCenter
open QuarterCover (phase phase_lift)
open scoped CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable {N : ℕ} [NeZero N]
local notation "j" => BalancedCover.comparison (C := C)

/-- Naturality of a pivot applied to its own component gives the double-dual
identity needed to lift the pivot through the forgetful functor. -/
def liftComponent (p : PivotalStructure C) (A : Cover C N) :
    A ≅ (doubleDual (Cover C N)).obj A :=
  isoMk (p.iso.app A.obj) (by
    have h : p.iso.hom.app ((doubleDual C).obj A.obj) =
        (doubleDual C).map (p.iso.hom.app A.obj) :=
      (cancel_epi (p.iso.hom.app A.obj)).mp (p.iso.hom.naturality (p.iso.hom.app A.obj))
    change p.iso.hom.app A.obj ≫ (doubleDual C).map A.lift.hom =
      A.lift.hom ≫ (doubleDual C).map (p.iso.hom.app A.obj)
    rw [← h]
    exact (p.iso.hom.naturality A.lift.hom).symm)

/-- Pull back any pivotal structure of the base to the cyclic root cover. -/
def liftPivot (N : ℕ) [NeZero N] (p : PivotalStructure C) : PivotalStructure (Cover C N) where
  iso := NatIso.ofComponents (liftComponent p) fun f => Subtype.ext (p.iso.hom.naturality f.1)
  tensor A B := Subtype.ext (p.tensor A.obj B.obj)

variable (p : PivotalStructure (Cover C N))

/-- The isomorphism in the base underlying a pivot component. -/
def component (A : Cover C N) : A.obj ≅ (doubleDual C).obj A.obj :=
  (forget C N).mapIso (p.iso.app A)

theorem component_natural {A B : Cover C N} (f : A.obj ⟶ B.obj)
    (hf : f ≫ B.lift.hom = A.lift.hom ≫ (doubleDual C).map f) :
    f ≫ (component p B).hom = (component p A).hom ≫ (doubleDual C).map f :=
  congrArg (fun g => (forget C N).map g) (p.iso.hom.naturality (show A ⟶ B from ⟨f, hf⟩))

theorem component_tensor (A B : Cover C N) :
    (component p (A ⊗ B)).hom =
      ((component p A).hom ⊗ₘ (component p B).hom) ≫ (doubleDualTensor A.obj B.obj).hom :=
  congrArg (fun g => (forget C N).map g) (p.tensor A B)

/-- Restrict a pivot to the normalized lifts. -/
def restrictionComponent (A : BalancedCover.Cover C) :
    A ≅ (doubleDual (BalancedCover.Cover C)).obj A :=
  SphericalCover.isoMk (component p (normalized N A)) (by
    have d : ((doubleDual (BalancedCover.Cover C)).obj A).lift.1.hom =
        (doubleDual C).map A.lift.1.hom :=
      (cancel_epi A.lift.1.hom).mp (BalancedCover.bidualIso C A).hom.2
    rw [d]
    exact (p.iso.hom.app (normalized N A)).2)

/-- The pivot of the cover restricts to the sphericalization of the base. -/
def restrict : PivotalStructure (BalancedCover.Cover C) where
  iso := NatIso.ofComponents (restrictionComponent p) fun {A B} f =>
    Subtype.ext (component_natural p (A := normalized N A) (B := normalized N B) f.1 f.2)
  tensor A B := Subtype.ext (component_tensor p (normalized N A) (normalized N B))

/-- The pivotal dimension upstairs is computed by the projected component. -/
theorem component_dimension (A : Cover C N) :
    pivotalDimension ℂ p A = quantumDimension ℂ (component p A).hom := by
  let e := TensorCategory.unitEndEquiv (C := C) (k := ℂ)
  let E := TensorCategory.unitEndEquiv (C := Cover C N) (k := ℂ)
  have val (z : ℂ) : (E z).asHom.1 = (e z).asHom := rfl
  change E.symm (p.dim A) = e.symm (leftQuantumTrace (component p A).hom)
  apply e.injective
  rw [AlgEquiv.apply_symm_apply]
  apply End.ext
  rw [← val, AlgEquiv.apply_symm_apply]
  rfl

/-- The ratio of the dimensions on a simple of the root cover. -/
theorem ratio_of_component (A : Cover C N) [Simple A.obj] (c : ℂ) (hn : c ≠ 0)
    (h : (component p A).hom = c • (j).hom.app A.obj) :
    pivotalDimension ℂ p (Aᘁ : Cover C N) / pivotalDimension ℂ p A = (c ^ 2)⁻¹ := by
  let u : A.obj ≅ (doubleDual C).obj A.obj := (j).app A.obj
  have e : component p A = FusionCenter.scaleIso ℂ u c hn := Iso.ext h
  have d : (component p (Aᘁ : Cover C N)).hom = rightAdjointMate (component p A).inv :=
    congrArg Subtype.val (pivotal_dual_component p (Iso.ext (pivotal_unit_component p)) A)
  rw [component_dimension, component_dimension, d, e]
  change quantumDimensionLinear ℂ (A.objᘁ : C) (rightAdjointMate (c⁻¹ • u.inv)) /
    quantumDimensionLinear ℂ A.obj (c • u.hom) = _
  have b : quantumDimension ℂ (rightAdjointMate u.inv) = quantumDimension ℂ u.hom :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
      (BalancedCover.balanced_simple A.obj).symm
  rw [show rightAdjointMate (c⁻¹ • u.inv) = c⁻¹ • rightAdjointMate u.inv by simp [rightAdjointMate],
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, quantumDimensionLinear_apply,
    quantumDimensionLinear_apply, b]
  field_simp [hn, simple_quantumDimension_ne_zero ℂ u]

/-- The slope bound on simple classes applies to any representative. -/
theorem ratio_pow (m : ℕ) (hm : ∀ i, pivotalSlope ℂ p i ^ m = 1)
    (A : Cover C N) [Simple A] :
    (pivotalDimension ℂ p (Aᘁ : Cover C N) / pivotalDimension ℂ p A) ^ m = 1 := by
  have iso {X Y : Cover C N} (e : X ≅ Y) : pivotalDimension ℂ p X = pivotalDimension ℂ p Y :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Cover C N)).symm (pivotalDimension_iso p e)
  have h := hm (SimpleClass.of A)
  rw [pivotalSlope, iso (SimpleClass.repOfIso A), ← iso (dualIso (SimpleClass.repOfIso A))] at h
  exact h

variable (C N)

/-- The tautological pivot has slope order dividing `N`. -/
theorem canonical_bound (i : SimpleClass (Cover C N)) :
    pivotalSlope ℂ (pivotal C N) i ^ N = 1 := by
  let := simple_underlying i.rep
  obtain ⟨z,hz⟩ := exists_phase i.rep
  have h : (component (pivotal C N) i.rep).hom = z.val.val • (j).hom.app i.rep.obj := by
    change i.rep.lift.hom = _
    rw [← phase_lift, hz, Linear.smul_comp, Category.id_comp]
  rw [pivotalSlope, ratio_of_component _ i.rep _ z.val.ne_zero h, inv_pow, ← pow_mul,
    (mem_rootsOfUnity' ..).mp z.property, inv_one]

end CatLib.RootCover
