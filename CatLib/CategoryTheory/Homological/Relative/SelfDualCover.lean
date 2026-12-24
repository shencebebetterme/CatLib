/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:20:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.DualExactness
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # Dualizing a quotient of a self-dual object
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Module MonoidalCategory
namespace SelfDualCover
attribute [local instance 2000] RightRigidCategory.rightDual
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  {P V : C}

/-- A one-dimensional Hom space singles out an actual subobject of the target. -/
theorem unique_subobject [Simple V] (h : finrank k (V ⟶ P) = 1) (i : V ⟶ P) [Mono i] :
    ∃! S : Subobject P, Nonempty (V ≅ (S : C)) := by
  refine ⟨Subobject.mk i, ⟨(Subobject.underlyingIso i).symm⟩, ?_⟩
  rintro S ⟨e⟩
  have le (f g : V ⟶ P) [Mono f] [Mono g] : Subobject.mk f ≤ Subobject.mk g := by
    have nz : g ≠ 0 := fun z => Simple.not_isZero _ (IsZero.of_mono_eq_zero g z)
    have sp := (finrank_eq_one_iff_of_nonzero g nz).mp h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      (show f ∈ Submodule.span k {g} from sp.symm ▸ Submodule.mem_top)
    exact Subobject.mk_le_mk_of_comm (a • 𝟙 V) (by rw [Linear.smul_comp, id_comp, ha])
  rw [← Subobject.mk_eq_of_comm (e.hom ≫ S.arrow) e rfl]
  exact le_antisymm (le _ _) (le _ _)

variable [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C]

/-- The dual of a map onto the tensor unit, transported by self-duality. -/
def inclusion (p : P ⟶ 𝟙_ C) (d : (Pᘁ : C) ≅ P) : 𝟙_ C ⟶ P :=
  (rightDualIso exactPairingUnit (RightRigidCategory.rightDual (𝟙_ C)).exact).hom ≫
    rightAdjointMate p ≫ d.hom

variable [MultiringCategory k C] {K : C} {j : K ⟶ P} {p : P ⟶ 𝟙_ C}
  {w : j ≫ p = 0} (h : (ShortComplex.mk j p w).ShortExact)
  (d : (Pᘁ : C) ≅ P)

include k h in
theorem mono : Mono (inclusion p d) := by
  have : Mono (rightAdjointMate p) := (rightDual_shortExact k _ h).mono_f
  unfold inclusion
  infer_instance

/-- The cokernel of this inclusion is the dual of the kernel, canonically
for the chosen self-duality. -/
def quotient : cokernel (inclusion p d) ≅ (Kᘁ : C) :=
  cokernel.mapIso _ (rightAdjointMate p)
    (rightDualIso exactPairingUnit (RightRigidCategory.rightDual (𝟙_ C)).exact)
    d.symm (by simp [inclusion]) ≪≫
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (rightAdjointMate p))
    (rightDual_shortExact k _ h).gIsCokernel

omit [MultiringCategory k C] in
include d in
theorem rank [MonoidalLinear k C] (one : finrank k (P ⟶ 𝟙_ C) = 1) :
    finrank k (𝟙_ C ⟶ P) = 1 := by
  let e := Linear.homCongr k (λ_ P).symm (Iso.refl (𝟙_ C)) ≪≫ₗ
    tensorRightHomLinearEquiv k (𝟙_ C) P (Pᘁ : C) (𝟙_ C) ≪≫ₗ
      Linear.homCongr k (Iso.refl _) ((λ_ (Pᘁ : C)) ≪≫ d)
  exact e.finrank_eq.symm.trans one

variable [Simple (𝟙_ C)] (one : finrank k (P ⟶ 𝟙_ C) = 1)

include h d one in
theorem unique_unit : ∃! S : Subobject P, Nonempty (𝟙_ C ≅ (S : C)) := by
  let := mono k h d
  exact unique_subobject k (rank k d one) (inclusion p d)

/-- Any embedded copy of the unit gives the same quotient. -/
def quotientOfMono (i : 𝟙_ C ⟶ P) [Mono i] : cokernel i ≅ (Kᘁ : C) := by
  let := mono k h d
  have eq : Subobject.mk i = Subobject.mk (inclusion p d) :=
    (unique_unit k h d one).unique ⟨(Subobject.underlyingIso i).symm⟩
      ⟨(Subobject.underlyingIso _).symm⟩
  exact cokernel.mapIso _ (inclusion p d) (Subobject.isoOfMkEqMk _ _ eq)
    (Iso.refl _) (by simp) ≪≫ quotient k h d

end SelfDualCover

end CatLib
