/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.TensorPower
public import CatLib.TensorCategory.FSIndicator.Generalized
public import CatLib.TensorCategory.Center.Semisimple.Rotation
public import CatLib.TensorCategory.Pivotal.Spherical.Families
public import CatLib.TensorCategory.Split.Semisimple

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
open CatLib (tensorPowerObject tensorPowerShift tensorPowerSplit)
/-! # The algebra of the rotations behind the generalized indicators -/

open CategoryTheory MonoidalCategory ExactPairing

attribute [local instance_reducible] CatLib.tensorPowerObject

namespace CatLib.FusionCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalStructure C]

-- the dual of the unit is the chosen one, not the unit itself
attribute [local instance 10000] RightRigidCategory.rightDual

/-- The loop of the unit closed up by the pivotal coevaluation is trivial. -/
lemma pivotalLoop_unit :
    pivotalCoevaluation (𝟙_ C) ≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ = 𝟙 (𝟙_ C) := by
  have h : ChosenPivotal.pivotalIso (𝟙_ C) = FusionCenter.doubleDualUnit :=
    Iso.ext (pivotal_unit_component (inferInstance : PivotalStructure C))
  rw [pivotalCoevaluation, h, Category.assoc]
  exact inverseQuantumTrace_doubleDualUnit

namespace FSRotation

variable {X : C} (b : HalfBraiding X)

omit [RightRigidCategory C] [PivotalStructure C] in
/-- The half-braiding of the unit object is the unitors. -/
lemma inv_unit : (b.β (𝟙_ C)).inv = (λ_ X).hom ≫ (ρ_ X).inv := by
  rw [← cancel_epi (b.β (𝟙_ C)).hom, Iso.hom_inv_id, HalfBraiding.β_unit_hom b]
  simp

omit [RightRigidCategory C] [PivotalStructure C] in
/-- The inverse half-braiding at a tensor product crosses one factor after the other. -/
lemma inv_tensor (U U' : C) :
    (b.β (U ⊗ U')).inv = 𝟙 _ ⊗≫ U ◁ (b.β U').inv ⊗≫ (b.β U).inv ▷ U' ⊗≫ 𝟙 _ := by
  rw [← cancel_epi (b.β (U ⊗ U')).hom, Iso.hom_inv_id, b.monoidal]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (b.β U).hom ▷ U' ⊗≫ U ◁ ((b.β U').hom ≫ (b.β U').inv) ⊗≫
        (b.β U).inv ▷ U' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((b.β U).hom ≫ (b.β U).inv) ▷ U' ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- A strand `U` slid around `X`: it is created on the left, passes behind `X` and is closed up
through `φ`. -/
def slide (U : C) {W W' : C} (φ : W ⊗ U ⟶ U ⊗ W') (f : X ⟶ W) : X ⟶ W' :=
  leftPartialTrace U ((b.β U).inv ≫ f ▷ U ≫ φ)

/-- Sliding two strands one after the other is sliding their tensor product. -/
lemma slide_slide {V U W W' W'' : C} (ψ : W ⊗ V ⟶ V ⊗ W') (φ : W' ⊗ U ⟶ U ⊗ W'')
    (f : X ⟶ W) :
    slide b U φ (slide b V ψ f) = slide b (V ⊗ U)
      ((α_ W V U).inv ≫ ψ ▷ U ≫ (α_ V W' U).hom ≫ V ◁ φ ≫ (α_ V U W'').inv) f := by
  rw [slide, slide, slide, leftPartialTrace_tensor, ← leftPartialTrace_whiskerRight,
    ← leftPartialTrace_naturality]
  refine congrArg (fun t => leftPartialTrace U (leftPartialTrace V t)) ?_
  rw [inv_tensor]
  monoidal

/-- Sliding the empty strand does nothing. -/
lemma slide_unit {W : C} (f : X ⟶ W) :
    slide b (𝟙_ C) ((ρ_ W).hom ≫ (λ_ W).inv) f = f := by
  rw [slide, inv_unit]
  calc
    _ = 𝟙 _ ⊗≫ (pivotalCoevaluation (𝟙_ C) ≫ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C)) ▷ X ⊗≫ f := by
      rw [leftPartialTrace_eq]
      calc
        _ = 𝟙 _ ⊗≫ pivotalCoevaluation (𝟙_ C) ▷ X ⊗≫
            ((((𝟙_ C)ᘁ : C) ⊗ 𝟙_ C) ◁ f ≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ ▷ W) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [pivotalLoop_unit]; monoidal

/-- The rebracketing by which `l` steps act: `V^⊗n ⊗ V^⊗l ≅ V^⊗l ⊗ V^⊗n`, by associators and
unitors alone. -/
def shiftIso (V : C)
    (n : ℕ) : ∀ l : ℕ, tensorPowerObject V n ⊗ tensorPowerObject V l ≅ tensorPowerObject V l ⊗ tensorPowerObject V n
  | 0 => ρ_ _ ≪≫ (λ_ _).symm
  | l + 1 => (α_ _ _ _).symm ≪≫ whiskerRightIso (tensorPowerShift V n) (tensorPowerObject V l) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso V (shiftIso V n l) ≪≫ (α_ _ _ _).symm

omit [RightRigidCategory C] [PivotalStructure C] in
lemma powerCut_zero_left (V : C) (q : ℕ) (h : q + 0 = q) :
    powerCut V 0 q q h = λ_ (tensorPowerObject V q) := by
  simp [powerCut, tensorPowerConcat]

omit [RightRigidCategory C] [PivotalStructure C] in
lemma powerCut_succ_left (V : C) (p q c : ℕ) (h : q + (p + 1) = c + 1) :
    powerCut V (p + 1) q (c + 1) h =
      α_ _ _ _ ≪≫ whiskerLeftIso V (powerCut V p q c (by omega)) := by
  obtain rfl : c = q + p := by omega
  simp [powerCut, tensorPowerConcat]

omit [RightRigidCategory C] [PivotalStructure C] in
/-- Rebracketing past one factor in front of a merge is a merge past one factor. -/
lemma shift_powerCut (V : C) (p q : ℕ) {c : ℕ} (h : p + q = c) :
    (tensorPowerShift V p).inv ▷ tensorPowerObject V q ≫ (α_ (tensorPowerObject V p) V (tensorPowerObject V q)).hom ≫
        (powerCut V p (q + 1) (c + 1) (by omega)).hom =
      (powerCut V (p + 1) q (c + 1) (by omega)).hom := by
  induction p generalizing c with
  | zero =>
    obtain rfl : c = q := by omega
    rw [powerCut_succ_left, powerCut_zero_left, powerCut_zero_left]
    change ((ρ_ V).hom ≫ (λ_ V).inv) ▷ tensorPowerObject V c ≫ (α_ (𝟙_ C) V (tensorPowerObject V c)).hom ≫
      (λ_ (V ⊗ tensorPowerObject V c)).hom =
        (α_ V (𝟙_ C) (tensorPowerObject V c)).hom ≫ V ◁ (λ_ (tensorPowerObject V c)).hom
    monoidal
  | succ p ih =>
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [powerCut_succ_left, powerCut_succ_left V (p + 1)]
    change (V ◁ (tensorPowerShift V p).inv ≫ (α_ V (tensorPowerObject V p) V).inv) ▷ tensorPowerObject V q ≫
      (α_ (V ⊗ tensorPowerObject V p) V (tensorPowerObject V q)).hom ≫
        (α_ V (tensorPowerObject V p) (V ⊗ tensorPowerObject V q)).hom ≫
          V ◁ (powerCut V p (q + 1) (c + 1) (by omega)).hom =
      (α_ V (V ⊗ tensorPowerObject V p) (tensorPowerObject V q)).hom ≫
        V ◁ (powerCut V (p + 1) q (c + 1) (by omega)).hom
    rw [← ih (c := c) (by omega)]
    monoidal

omit [RightRigidCategory C] [PivotalStructure C] in
lemma powerCut_zero_right (V : C) (n : ℕ) (h : 0 + n = n) :
    (powerCut V n 0 n h).hom = (ρ_ (tensorPowerObject V n)).hom :=
  tensorPowerConcat_unit V n

omit [RightRigidCategory C] [PivotalStructure C] in
/-- The shift is the comparison of the two merges. -/
lemma shiftIso_eq (V : C) (n : ℕ) :
    ∀ (l : ℕ) {c : ℕ} (h : n + l = c),
      (shiftIso V n l).hom = (powerCut V n l c (by omega)).hom ≫ (powerCut V l n c h).inv
  | 0, c, h => by
    obtain rfl : c = n := by omega
    rw [powerCut_zero_right, powerCut_zero_left]
    rfl
  | l + 1, c, h => by
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have key : (α_ (tensorPowerObject V n) V (tensorPowerObject V l)).hom ≫
        (powerCut V n (l + 1) (c + 1) (by omega)).hom =
        (tensorPowerShift V n).hom ▷ tensorPowerObject V l ≫
          (powerCut V (n + 1) l (c + 1) (by omega)).hom := by
      rw [← shift_powerCut V n l (c := c) (by omega)]
      exact (hom_inv_whiskerRight_assoc _ _ _).symm
    refine (cancel_epi (α_ (tensorPowerObject V n) V (tensorPowerObject V l)).hom).1 ?_
    refine Eq.trans ?_ ((congrArg (· ≫ (powerCut V (l + 1) n (c + 1) (by omega)).inv)
      key.symm).trans (Category.assoc _ _ _))
    rw [powerCut_succ_left, powerCut_succ_left]
    change (α_ (tensorPowerObject V n) V (tensorPowerObject V l)).hom ≫
        (α_ (tensorPowerObject V n) V (tensorPowerObject V l)).inv ≫
          (tensorPowerShift V n).hom ▷ tensorPowerObject V l ≫
            (α_ V (tensorPowerObject V n) (tensorPowerObject V l)).hom ≫
              V ◁ (shiftIso V n l).hom ≫ (α_ V (tensorPowerObject V l) (tensorPowerObject V n)).inv =
      ((tensorPowerShift V n).hom ▷ tensorPowerObject V l ≫
          (α_ V (tensorPowerObject V n) (tensorPowerObject V l)).hom ≫
            V ◁ (powerCut V n l (c) (by omega)).hom) ≫
        V ◁ (powerCut V l n (c) (by omega)).inv ≫ (α_ V (tensorPowerObject V l) (tensorPowerObject V n)).inv
    rw [shiftIso_eq V n l (c := c) (by omega)]
    monoidal

/-- A strand closed up on the right after passing `X`. -/
def slideBack (U : C) {W W' : C} (φ : U ⊗ W ⟶ W' ⊗ U) (f : X ⟶ W) : X ⟶ W' :=
  rightPartialTrace U ((b.β U).hom ≫ U ◁ f ≫ φ)

/-- Backward slides compose to a backward slide of the tensor product. -/
lemma slideBack_slideBack {U V W W' W'' : C} (ψ : V ⊗ W ⟶ W' ⊗ V) (φ : U ⊗ W' ⟶ W'' ⊗ U)
    (f : X ⟶ W) :
    slideBack b U φ (slideBack b V ψ f) = slideBack b (U ⊗ V)
      ((α_ U V W).hom ≫ U ◁ ψ ≫ (α_ U W' V).inv ≫ φ ▷ V ≫ (α_ W'' U V).hom) f := by
  rw [slideBack, slideBack, slideBack, rightPartialTrace_tensor,
    ← rightPartialTrace_whiskerLeft, ← rightPartialTrace_naturality]
  refine congrArg (fun t => rightPartialTrace U (rightPartialTrace V t)) ?_
  rw [b.monoidal]
  monoidal

/-- Closing the unit on the right is trivial. -/
lemma slideBack_unit {W : C} (f : X ⟶ W) :
    slideBack b (𝟙_ C) ((λ_ W).hom ≫ (ρ_ W).inv) f = f := by
  have hc : η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫
      pivotalEvaluation (𝟙_ C) = 𝟙 (𝟙_ C) :=
    catDim_unit
  rw [slideBack, HalfBraiding.β_unit_hom, rightPartialTrace_eq]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ⊗≫
        (f ▷ (𝟙_ C ⊗ ((𝟙_ C)ᘁ : C)) ≫ W ◁ pivotalEvaluation (𝟙_ C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ pivotalEvaluation (𝟙_ C)) ⊗≫ f ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hc]; monoidal

end FSRotation

namespace FSRotation

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (Y : Center C)

/-- `l` forward steps slide the strand `V^⊗l` around `X`. -/
theorem rotateForward_pow_apply (V : C) (n : ℕ) :
    ∀ (l : ℕ) (f : Y.1 ⟶ tensorPowerObject V n),
      (rotateForward k Y V n ^ l) f = slide Y.2 (tensorPowerObject V l) (shiftIso V n l).hom f
  | 0, f => (slide_unit Y.2 f).symm
  | l + 1, f => by
    rw [pow_succ, Module.End.mul_apply, rotateForward_pow_apply V n l]
    refine (slide_slide Y.2 (tensorPowerShift V n).hom (shiftIso V n l).hom f).trans ?_
    rfl

/-- `l` backward steps close the strand `V^⊗l` on the right. -/
theorem rotateBackward_pow_apply (V : C) (n : ℕ) :
    ∀ (l : ℕ) (f : Y.1 ⟶ tensorPowerObject V n),
      (rotateBackward k Y V n ^ l) f = slideBack Y.2 (tensorPowerObject V l) (shiftIso V n l).inv f
  | 0, f => (slideBack_unit Y.2 f).symm
  | l + 1, f => by
    rw [pow_succ', Module.End.mul_apply, rotateBackward_pow_apply V n l]
    refine (slideBack_slideBack Y.2 (shiftIso V n l).inv (tensorPowerShift V n).inv f).trans ?_
    refine congrArg (fun φ => slideBack Y.2 (tensorPowerObject V (l + 1)) φ f) ?_
    simp [shiftIso]

/-- `l` forward steps are the block rotation by `V^⊗l`. -/
theorem rotateForward_pow_eq_blockForward (V : C) (n l : ℕ) :
    rotateForward k Y V n ^ l = Center.blockForward k Y (shiftIso V n l).hom :=
  LinearMap.ext fun f => rotateForward_pow_apply k Y V n l f

/-- `l` backward steps are the backward block rotation by `V^⊗l`. -/
theorem rotateBackward_pow_eq_blockBackward (V : C) (n l : ℕ) :
    rotateBackward k Y V n ^ l = Center.blockBackward k Y (shiftIso V n l).inv :=
  LinearMap.ext fun f => rotateBackward_pow_apply k Y V n l f

end FSRotation

end CatLib.FusionCategory
