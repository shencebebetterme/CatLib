/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:39:49 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.BinaryPresentation
public import CatLib.TensorCategory.Equivariantization.PositiveRibbon

/-! # Positive ribbon traces with adjoints on all binary tensors

The forgetful functor is an equivalence, surjective on objects, with
identity tensor comparisons. A single dagger gives the tensor product
rule for all arrows, unitary crossings, unitors and twists, and positive trace
pairings. This statement separates these properties from the unitarity
of associators required in a unitary fusion category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter CStarCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

universe u v
variable {C : Type u} [Category.{v} C] [BraidedFusionCategory ℂ C] {r : RibbonStructure C}

/-- A positive pairing for a pullback ribbon is also positive when computed
after applying the original ribbon functor. -/
theorem RibbonStructure.positivePairing_map {D : Type*} [Category* D] [BraidedFusionCategory ℂ D]
    [CStarCategory D] {s : RibbonStructure D} (p : PositiveRibbon r)
    (F : D ⥤ C) [F.Additive] [F.Linear ℂ] [F.Braided] [F.Faithful]
    (t : TensorCategory.PreservesTwist F s.θ r.θ) :
    r.toBraidingTwist.toPivotal.PositivePairing F := by
  have h := (p.of_preservesTwist F t).positivePairing
  intro X Y
  obtain ⟨herm,pos⟩ := h X Y
  constructor
  · intro f g
    obtain ⟨a,h₁,h₂⟩ := herm f g
    exact ⟨a,(s.rightTrace_map_iff r F t _ _).mp h₁,(s.rightTrace_map_iff r F t _ _).mp h₂⟩
  · intro f hf
    obtain ⟨a,ha,hf⟩ := pos f hf
    exact ⟨a,ha,(s.rightTrace_map_iff r F t _ _).mp hf⟩

/-- All two-input adjoint identities, on a category of presentations
of the original objects. The source retains the given modular data. -/
def RibbonStructure.HasBinaryDagger (r : RibbonStructure C) : Prop :=
  ∃ (P : ObjectPresentation.{0,v,u,v} ℂ C)
    (_ : CStarCategory P.Obj) (_ : BraidedCategory P.Obj) (_ : P.eval.Braided)
    (s : RibbonStructure P.Obj),
    Function.Surjective P.eval.obj ∧
    TensorCategory.PreservesTwist P.eval s.θ r.θ ∧
    (s.IsModular ℂ ↔ r.IsModular ℂ) ∧
    (∀ {X Y U V : P.Obj} (f : X ⟶ Y) (g : U ⟶ V),
      dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g) ∧
    (∀ X Y : P.Obj, IsUnitaryIso (β_ X Y)) ∧
    (∀ X : P.Obj, IsUnitaryIso (λ_ X)) ∧
    (∀ X : P.Obj, IsUnitaryIso (ρ_ X)) ∧
    (∀ X : P.Obj, IsUnitaryIso (s.θ.app X)) ∧
    r.toBraidingTwist.toPivotal.PositivePairing P.eval

/-- No dagger or choice of bases is required on the input category. -/
theorem FusionCenter.PositiveRibbon.hasBinaryDagger (p : PositiveRibbon r) :
    r.HasBinaryDagger := by
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  obtain ⟨d⟩ := Semisimple.nonempty_cstar C (IsMultifusionCategory.semisimple (k := ℂ))
  obtain ⟨w,h,u,l⟩ := exists_normalized_metric r
  let P := binaryPresentation w
  let s := r.pullback P.eval
  have t : TensorCategory.PreservesTwist P.eval s.θ r.θ := r.map_pullback P.eval
  let := BraidedFusionCategory.ofExisting ℂ P.Obj
  exact ⟨P,Binary.cstar w,Binary.braiding w,Binary.braided w,s,
    fun X => ⟨P.tag X (P.choose X),rfl⟩,t,TensorCategory.isModular_iff_of_preservesTwist ℂ _ t,
    Binary.tensor_dagger w h,Binary.crossing_unitary w u,Binary.left_unitary w l,
    Binary.right_unitary w (Binary.crossing_unitary w u) (Binary.left_unitary w l),s.twist_unitary,
    RibbonStructure.positivePairing_map p P.eval t⟩

end CatLib
