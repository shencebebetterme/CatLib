/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:55:36 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeFiniteComponents
public import CatLib.FusionCategory.Grading.HomogeneousCancellation
public import CatLib.FusionCategory.DominantRetracts
public import CatLib.TensorCategory.Duality.Simplicity
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-!
# Split homogeneous tests in arbitrary rank

For the crossing construction of quantum-topology, GCentre/Anchor (R1449),
a retract of the unit suffices. No normalization of traces or pivot is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.SemisimpleGrading
open CategoryTheory MonoidalCategory Limits TensorContraction
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] neutralMonoidal

variable (k : Type*) [Field k] [IsAlgClosed k] {C G : Type*} [Group G] [Category* C]
    [TensorCategory k C] [SemisimpleMultitensorCategory k C] (γ : SemisimpleGrading k C G)
local notation "ss" => SemisimpleMultitensorCategory.semisimple (k := k) (C := C)
local notation "P" => component k γ 1

/-- A homogeneous test object, an opposite degree and a split unit. -/
structure Anchor (g : G) where
  V : C
  V' : C
  mem : component k γ g V
  mem' : component k γ g⁻¹ V'
  r : Retract (𝟙_ C) (V ⊗ V')

/-- Taking a right dual reverses the degree. This uses no global
finiteness or choice of a pivotal structure. -/
theorem component_rightDual {g : G} {X : C} (hX : component k γ g X) :
    component k γ g⁻¹ (Xᘁ : C) := by
  rintro i ⟨f,hf⟩
  let e := tensorRightHomLinearEquiv k i.rep X (Xᘁ : C) (𝟙_ C)
  have hx : e.symm (f ≫ (λ_ (Xᘁ : C)).inv) ≠ 0 :=
    (map_ne_zero_iff _ e.symm.injective).mpr (by simpa using hf)
  let u := (ss (𝟙_ C)).simple_of_scalar_end k (IsTensorCategory.unit_scalars (k := k))
  let := epi_of_nonzero_to_simple hx
  let (j : SimpleClass C) := projective_of_semisimple ss j.rep
  have v : component k γ (γ.degree i * g) (𝟙_ C) :=
    (simpleSupport _).prop_of_epi (e.symm (f ≫ (λ_ (Xᘁ : C)).inv))
      (component_tensor k ss γ ((component_rep_iff k γ _ i).mpr rfl) hX)
  have one : P (𝟙_ C) := (P).prop_unit
  let l := SimpleClass.of (𝟙_ C)
  have el (x : G) (q : component k γ x (𝟙_ C)) : γ.degree l = x :=
    (component_rep_iff k γ x l).mp ((simpleSupport {i : SimpleClass C | γ.degree i = x}).prop_of_mono
      (SimpleClass.repOfIso (𝟙_ C)).hom q)
  exact eq_inv_of_mul_eq_one_left ((el _ v).symm.trans (el _ one))

/-- A simple homogeneous object supplies a split test in each occupied degree. -/
def anchor (hf : γ.IsFaithful) (g : G) : Anchor k γ g := by
  let i := (hf g).choose
  let V := i.rep
  have hv := (component_rep_iff k γ g i).mpr (hf g).choose_spec
  let D := (Vᘁ : C)
  let u := (ss (𝟙_ C)).simple_of_scalar_end k (IsTensorCategory.unit_scalars (k := k))
  let m := (coevaluation_mono_evaluation_epi V D (id_nonzero V)).1
  have e : IsSubquotientOf (𝟙_ C) (V ⊗ D) := ⟨_, η_ V D, 𝟙 _, m, inferInstance⟩
  let r := ((IsSubquotientOf.iff_retract (projective_of_semisimple ss)).mp e).some
  exact ⟨V,D,hv,component_rightDual k γ hv,r⟩

namespace Anchor
variable {k γ} {g : G} (a : Anchor k γ g)

theorem retract_mem {W : C} (hW : component k γ g W) : P (a.V' ⊗ W) := by
  simpa using component_tensor k ss γ a.mem' hW

omit [IsAlgClosed k] [SemisimpleMultitensorCategory k C] in
theorem eq_of_whiskerRight {X Y : C} {f h : X ⟶ Y} (e : f ▷ a.V = h ▷ a.V) : f = h := by
  simpa using congrArg (contract a.r) e

def restrict {U V : C} (d : ∀ W, component k γ g W → (U ⊗ W ⟶ V ⊗ W)) : U ⟶ V :=
  contract a.r (d a.V a.mem)

theorem eq_whiskerRight {U V : C} (d : ∀ W, component k γ g W → (U ⊗ W ⟶ V ⊗ W))
    (nat : ∀ {X Y} (hx : component k γ g X) (hy : component k γ g Y) (f : X ⟶ Y),
      U ◁ f ≫ d Y hy = d X hx ≫ V ◁ f)
    (mod : ∀ X Y (hx : component k γ g X) (_hy : P Y)
      (hxy : component k γ g (X ⊗ Y)),
      d (X ⊗ Y) hxy = (α_ _ _ _).inv ≫ d X hx ▷ Y ≫ (α_ _ _ _).hom)
    (W : C) (hW : component k γ g W) : d W hW = a.restrict d ▷ W := by
  have hy := a.retract_mem hW
  have hm : component k γ g (a.V ⊗ (a.V' ⊗ W)) := by
    simpa using component_tensor k ss γ a.mem hy
  rw [restrict, contract_tensor, ← Category.assoc _ _ (V ◁ (expand a.r W).r),
    ← Category.assoc _ _ (V ◁ (expand a.r W).r), ← mod _ _ a.mem hy hm,
    ← Category.assoc, nat hW hm, Category.assoc, ← whiskerLeft_comp, Retract.retract,
    whiskerLeft_id, Category.comp_id]

omit [IsAlgClosed k] [SemisimpleMultitensorCategory k C] in
theorem incl_naturality {W W' : C} (f : W ⟶ W') :
    f ≫ (expand a.r W').i = (expand a.r W).i ≫ a.V ◁ a.V' ◁ f := by
  change f ≫ ((λ_ W').inv ≫ a.r.i ▷ W') ≫ (α_ a.V a.V' W').hom =
    (((λ_ W).inv ≫ a.r.i ▷ W) ≫ (α_ a.V a.V' W).hom) ≫ _
  simp only [Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  simp

omit [IsAlgClosed k] [SemisimpleMultitensorCategory k C] in
theorem proj_naturality {W W' : C} (f : W ⟶ W') :
    a.V ◁ a.V' ◁ f ≫ (expand a.r W').r = (expand a.r W).r ≫ f := by
  change _ ≫ (α_ a.V a.V' W').inv ≫ a.r.r ▷ W' ≫ (λ_ W').hom =
    ((α_ a.V a.V' W).inv ≫ a.r.r ▷ W ≫ (λ_ W).hom) ≫ f
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  simp

omit [IsAlgClosed k] [SemisimpleMultitensorCategory k C] in
theorem incl_tensor (W Y : C) :
    (expand a.r (W ⊗ Y)).i = (expand a.r W).i ▷ Y ≫ (α_ _ _ _).hom ≫ a.V ◁ (α_ _ _ _).hom := by
  change ((λ_ _).inv ≫ a.r.i ▷ _) ≫ (α_ a.V a.V' _).hom =
    (((λ_ W).inv ≫ a.r.i ▷ W) ≫ (α_ a.V a.V' W).hom) ▷ Y ≫ _
  monoidal

omit [IsAlgClosed k] [SemisimpleMultitensorCategory k C] in
theorem proj_tensor (W Y : C) :
    (expand a.r (W ⊗ Y)).r = a.V ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (expand a.r W).r ▷ Y := by
  change (α_ a.V a.V' _).inv ≫ a.r.r ▷ _ ≫ (λ_ _).hom =
    _ ≫ _ ≫ ((α_ a.V a.V' W).inv ≫ a.r.r ▷ W ≫ (λ_ W).hom) ▷ Y
  monoidal

end Anchor
end CatLib.SemisimpleGrading
