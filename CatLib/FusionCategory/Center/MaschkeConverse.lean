/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:51:56 +08:00
-/
module

public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Center.InductionProjector
public import CatLib.FusionCategory.Center.InductionTraceUnit
public import CatLib.TensorCategory.Pivotal.DualTrace
public import CatLib.CategoryTheory.Abelian.SimpleComponents

/-! # The converse to the Maschke criterion for the Drinfeld center

The regular trace of the induced unit is a nonzero central morphism
even in positive characteristic. Its restriction to the canonical
section is the trace of a single unit block. In a semisimple center
the induced unit contains the tensor unit with multiplicity one,
so evaluation of this trace at the algebra unit is nonzero.

No pivotal or spherical structure on the category is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [IsFusionCategory k C] [Fintype (SimpleClass C)]

local notation "U" => (𝟙_ C)
local notation "A" => centralInductionObj k (𝟙_ C)
local notation "s" => endCounitSection k (𝟙_ C)
local notation "δ" => endCounit k (𝟙_ C)


local notation "I" => inductionUnit (C := C) k

/-- Every central map into the induced unit from the tensor unit is
a scalar multiple of its canonical unit. -/
theorem inductionUnit_spans (g : 𝟙_ (Center C) ⟶ (A)) :
    ∃ c : k, g = c • (I) := by
  let a := (inductionAdjunction (C := C) k).2
  let ε := a.counit.app (U)
  have t : (I).f ≫ ε = 𝟙 (U) := a.left_triangle_components (𝟙_ (Center C))
  let : Simple (U) := FusionCategory.simpleUnit k
  let f : (U) ⟶ (U) := g.f ≫ ε
  obtain ⟨c,h⟩ := endomorphism_simple_eq_smul_id k f
  refine ⟨c,(a.homEquiv _ _).symm.injective ?_⟩
  change f = (c • (I).f) ≫ ε
  rw [Linear.smul_comp,t,h]

/-- The restriction of a nonzero central functional to the tensor unit
cannot vanish when the center is semisimple. -/
theorem inductionUnit_comp_ne_zero [IsFusionCategory k (Center C)]
    (f : (A) ⟶ 𝟙_ (Center C)) (hf : f ≠ 0) : (I) ≫ f ≠ 0 := by
  let : Simple (𝟙_ (Center C)) := FusionCategory.simpleUnit k
  intro zero
  apply hf
  apply hom_ext_from_simple k
  intro i g
  rw [comp_zero]
  by_contra h
  let := isIso_of_hom_simple h
  let r := inv (g ≫ f) ≫ g
  have e : r ≫ f = 𝟙 _ := by rw [show r = _ from rfl,Category.assoc,IsIso.inv_hom_id]
  obtain ⟨c,hc⟩ := inductionUnit_spans k r
  exact id_nonzero _ (by rw [← e,hc,Linear.smul_comp,zero,smul_zero])

theorem regularTrace_forget {D : Type*} [Category* D] [MonoidalCategory D] [RigidCategory D]
    {Z : Center D} (v : Z ⟶ (doubleDual (Center D)).obj Z) (m : Z ⊗ Z ⟶ Z) :
    (regularTrace v m).f = regularTrace v.f m.f := by
  simp only [regularTrace, Center.comp_f, Center.whiskerLeft_f, Center.whiskerRight_f,
    Center.associator_inv_f,Center.rightUnitor_inv_f]
  rfl

/-- The regular trace of the induced algebra does not vanish. -/
theorem induction_regularTrace_ne_zero (m : (A) ⊗ (A) ⟶ (A))
    (hm : m.f ≫ (δ) = ((δ) ⊗ₘ (δ)) ≫ (λ_ (U)).hom) :
    regularTrace (drinfeldIso (A)).hom m ≠ 0 := by
  have act := endCounitSection_action k (A) (δ) m hm
  have p := regularTrace_action (centerDrinfeld (A)) (s) m.f ((δ) ≫ (s)) act
  intro h
  have z := congrArg Center.Hom.f h
  rw [regularTrace_forget] at z
  change regularTrace (drinfeldIso (A)).hom.f m.f = 0 at z
  rw [centerDrinfeldIso_underlying] at z
  rw [z,comp_zero,Category.assoc,leftQuantumTrace_cyclic,Category.assoc] at p
  exact endCounitSection_unit_trace_ne_zero k p.symm

/-- The paired global dimension does not vanish if the center is fusion. -/
theorem categoricalDimOfIso_ne_zero_of_center [IsFusionCategory k (Center C)]
    (d : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    categoricalDimOfIso k d ≠ 0 := by
  obtain ⟨m,unit,hm⟩ := induction_multiplication (C := C) k
  have nz := inductionUnit_comp_ne_zero k _ (induction_regularTrace_ne_zero k m hm)
  have eq := regularTrace_action (drinfeldIso (A)).hom (I) m (𝟙 (A)) (by rw [Category.comp_id]; exact unit)
  rw [Category.id_comp] at eq
  rw [eq] at nz
  rw [← induction_unit_drinfeld_dimension k d]
  intro zero
  apply nz
  unfold quantumDimension at zero
  have t := (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.injective
    (zero.trans (map_zero _).symm)
  apply Center.ext
  change (leftQuantumTrace (drinfeldIso (A)).hom.f).asHom = 0
  rw [centerDrinfeldIso_underlying,t]
  rfl

end CatLib.FusionCenter

namespace CatLib
open CategoryTheory
attribute [local instance] FusionCenter.centerRigid
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
  [FusionCategory k C]

/-- Maschke criterion in either direction over an algebraically closed field. -/
theorem fusionCategory_center_iff :
    IsFusionCategory k (Center C) ↔ TensorCategory.globalDim k C ≠ 0 := by
  refine ⟨fun _ => ?_,fusionCategory_center_of_intrinsicDim_ne_zero k C⟩
  let := SimpleClass.fintype k C
  rw [FusionCategory.intrinsicDim_eq k C (FusionCenter.simpleDoubleDualIso k)]
  exact FusionCenter.categoricalDimOfIso_ne_zero_of_center k _

end CatLib
