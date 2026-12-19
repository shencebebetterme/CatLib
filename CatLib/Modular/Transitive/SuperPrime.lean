/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:27:28 +08:00
-/
module

public import CatLib.Modular.Transitive.SuperSubcategory
public import CatLib.FusionCategory.SuperWitt.MixedProduct

/-! # Separation of simple subcategories over the fermionic center -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option maxHeartbeats 1100000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "Sub" => ClosedSimpleClasses ℂ C
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "Z" => ClosedSimpleClasses.centralizer (⊤ : ClosedSimpleClasses ℂ C)
local notation "V" => ClosedSimpleClasses.trivial (C := C) ℂ
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
attribute [local instance] subBraided subLabels
set_option backward.isDefEq.respectTransparency false
/-- In a transitive super-modular category every intermediate subcategory
above the center is super-modular. These are its minimal nontrivial factors. -/
def SSimple (P : Sub) : Prop :=
  Z < P ∧ ∀ T, Z ≤ T → T ≤ P → T = Z ∨ T = P

theorem exists_ssimple {A : Sub} (lt : Z < A) : ∃ P, SSimple P ∧ P ≤ A := by
  let : Finite (Sub) := finite_classes
  let s : Set (Sub) := {P | Z < P ∧ P ≤ A}
  obtain ⟨P,hP,m⟩ := s.toFinite.exists_minimal (show s.Nonempty from ⟨A,lt,le_rfl⟩)
  refine ⟨P,⟨hP.1,fun T b le => ?_⟩,hP.2⟩
  exact or_iff_not_imp_left.mpr fun n =>
    le_antisymm le (m ⟨lt_of_le_of_ne b (Ne.symm n),le.trans hP.2⟩ le)

namespace SuperAction
variable (h : SuperAction r)
include h

theorem invertible (i : L) (inv : IsTensorInvertible i.rep) : i ∈ Z := by
  let B := OddLine.ofCenter h.slight.some
  apply (B.transparent i).mpr
  apply h.move.integral_square B i (z := 1)
  let p := r.toBraidingTwist.toPivotal
  obtain ⟨_,_⟩ := inv.pairing_isIso (i.repᘁ : C)
  let e := asIso (η_ i.rep (i.repᘁ : C))
  have dual : pivotalDimension ℂ p (i.repᘁ : C) = pivotalDimension ℂ p i.rep :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (r.isSpherical i.rep).symm
  have eq : pivotalDimension ℂ p (𝟙_ C) = pivotalDimension ℂ p (i.rep ⊗ (i.repᘁ : C)) :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (pivotalDimension_iso p e)
  rw [pivotalDimension_unit,pivotalDimension_tensor,dual,← sq] at eq
  rw [Int.cast_one]
  exact eq.symm

theorem adjoint {P : Sub} (p : SSimple P) : P.adjoint ⊔ Z = P := by
  apply (p.2 _ le_sup_right (sup_le P.adjoint_le_self p.1.le)).resolve_left
  intro eq
  apply p.1.not_ge
  intro i hi
  apply h.invertible
  apply (tensor_dual_trivial_iff_invertible (k := ℂ) i.rep).mp
  apply (trivial_property _).mp
  have mem : P.adjoint.property (i.rep ⊗ (i.repᘁ : C)) := by
    rw [property_adjoint]
    exact fun _ _ _ closed => closed _ ⟨i.rep,(P.simple_rep _).mpr hi,inferInstance,⟨Iso.refl _⟩⟩
  have le : P.adjoint ≤ Z := sup_eq_right.mp eq
  intro j nz
  exact h.slight.some.transparent_support i.rep j (le (mem j nz))
    (Module.finrank_pos_iff_exists_ne_zero.mpr nz)

theorem separates {P : Sub} (p : SSimple P) (T : Sub) (b : Z ≤ T) (n : ¬ P ≤ T) :
    T ≤ P.centralizer := by
  have common := (p.2 (T ⊓ P) (le_inf b p.1.le) inf_le_right).resolve_right fun e =>
    n (e ▸ (inf_le_left : T ⊓ P ≤ T))
  have eq := P.adjoint.centralizer_sup_mugerCenter
  rw [h.adjoint p] at eq
  rw [eq]
  apply (property_le_iff ..).mp
  rw [centralizer,centralizerClasses_property,property_adjoint,braidedCentralizer_adjoint_eq_projective]
  exact fun _ ha _ hb => h.slight.some.projective common.le ha hb

end SuperAction
end CatLib.Transitive
