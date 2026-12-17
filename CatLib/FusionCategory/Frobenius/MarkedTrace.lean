/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:25:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedPowers

/-! # The partial trace estimate on separately marked tensor powers -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiagonalObject
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter NumberField Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.reverseTensor centerRigid FusionCategory.center
  Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C E : Type 1} [Category.{0} C] [Category.{0} E]
    [FusionCategory ℂ C] [FusionCategory ℂ E]
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    (P : TargetTags ℂ E)
    [Fintype (SimpleClass C)]

/-- A common denominator for all the rows in a finite family of target
actions places the partial trace in the unit ball. -/
theorem trace_of_rows {A : Type 1} [Category.{0} A] [FusionCategory ℂ A]
    {Word : A → Prop} {s : WordMoves Word} {w : AbsoluteValue ℂ ℝ≥0} {r : PivotalStructure A}
    {X W D : A} (t : WordCoordinates s r w) (hX : Word X) (hW : Word W)
    (hl : t.norm.HasScalarLifts D) {L : X ⊗ D ⟶ D} {q : W ⟶ D} {i : D ⟶ W}
    (hs : t.norm.HasControlledShifts L q i)
    {ι : Type*} [Fintype ι] (Z : ι → A) (hZ : ∀ j, Word (Z j)) (F : ∀ j, Z j ⟶ W)
    {δ : ℂ} (hδ : δ ≠ 0)
    (h : ∀ m : ℕ, 0 < m → ∃ (n : ℕ) (j : Fin n → ι)
      (f : ∀ u, actionWord X W m ⟶ Z (j u)),
      (∀ u, s.good (δ • f u)) ∧ iteratedAction L q m ≫ i = ∑ u, f u ≫ F (j u)) :
    t.norm.size (actionPartialTrace r L) ≤ 1 := by
  refine t.norm.trace_le_one_of_expansion hX hW hl hs Z hZ F (1 / w δ) ?_
  intro m hm
  obtain ⟨n,j,f,hf,eq⟩ := h m hm
  refine ⟨n,j,f,fun u => ?_,eq⟩
  have hu := t.norm_good (hf u)
  rw [t.norm_scalar (WordCoordinates.actionWord_mem s hX hW m) (hZ (j u))] at hu
  exact (le_div_iff₀' (w.pos hδ)).mpr hu

namespace MarkedPowers
variable {T P} {U : Center C} (a : MarkedPowers T P U)

local notation "B" => P.bare (obj ℂ T)
local notation "L" => SimpleClass (Center C)

variable {s : WordMoves P.Word} {w : AbsoluteValue ℂ ℝ≥0} {r : PivotalStructure P.Obj}
    {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinitePlace K)
    (hw : ∀ z : K, (w (z : ℂ) : ℝ) = v z)
    (g : P.Tag (generatorPair T)) {δ : ℂ}

include hw g in
theorem trace (hδ : δ ≠ 0) (h : a.Bounded s δ) (t : WordCoordinates s r w)
    (hs : t.norm.HasWordSums) (hl : t.norm.HasScalarLifts B) :
    t.norm.size (actionPartialTrace r (a.act 0)) ≤ 1 := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨W,hW,q,i,hi⟩ := TargetTags.retract T P g hs B
  have shifts := t.norm.shifts_of_word_sums hs w
    (fun m hm _ _ => exists_pow_between_of_finitePlace v w hw m hm)
    t.norm_scalar (a.mem 0) hW (a.act 0) q i hi
  let Z (j : L) := a.Y j ⊗ W
  have hZ (j) : P.Word (Z j) := s.tensor (a.simple_mem j) hW
  exact trace_of_rows t (a.mem 0) hW hl shifts Z hZ
    (fun j => a.Y j ◁ q ≫ a.simpleAct j ≫ i) hδ (a.expansion h hW q i)

end MarkedPowers

local notation "V" => centralGenerator C

structure MarkedWires where
  powers : MarkedPowers T P (((centralGenerator C)ᘁ : Center C) ⊗ centralGenerator C)
  gen : P.Tag (generatorPair T)
  left : P.Tag (T.tensor.obj.obj ((centralGenerator C).1,mop (𝟙_ C)))
  right : P.Tag (T.tensor.obj.obj (𝟙_ C,mop (centralGenerator C).1))

namespace MarkedWires
variable {T P} (a : MarkedWires T P) (p : PivotalStructure C)

def enter : P.word a.gen ⟶ P.word a.left ⊗ (a.powers.X 0 ⊗ P.word a.right) :=
  InducedCategory.homMk (entrance ℂ T p (V).1)

def exit : P.word a.left ⊗ (𝟙_ P.Obj ⊗ P.word a.right) ⟶ P.word a.gen :=
  InducedCategory.homMk (exitWire ℂ T (V).1)

structure Bounded (s : WordMoves P.Word) (δ : ℂ) : Prop where
  iterates : a.powers.Bounded s δ
  enter : s.good (a.enter p)
  exit : s.good a.exit

def omega : P.word a.gen ⟶ P.word a.gen :=
  InducedCategory.homMk (deligneDiagonal ℂ T p (V).1 (sumSquares p)).asHom

theorem close (hp : p.IsSpherical) : a.omega p =
    a.enter p ≫ P.word a.left ◁
      (actionPartialTrace (P.pivot (delignePivotal ℂ T p)) (a.powers.act 0) ▷ P.word a.right) ≫
        a.exit := by
  apply InducedCategory.hom_ext
  have e := close_partialTrace ℂ T p _ hp (fun X _ => delignePivotal_left ℂ T p X)
    (fun Y _ => delignePivotal_right ℂ T p hp Y) (V).1
  rw [closeEquiv_eq] at e
  exact e.symm


variable {w : AbsoluteValue ℂ ℝ≥0} {s : WordMoves P.Word}
    (t : WordCoordinates s (P.pivot (delignePivotal ℂ T p)) w)

theorem ratio (i : SimpleClass C) :
    w (sumSquares p / pivotalDimension ℂ p i.rep) ≤ t.norm.size (a.omega p) := by
  obtain ⟨j,q,hjq⟩ := centralGenerator_summand i
  obtain ⟨e,he,hΩ⟩ := deligneDiagonal_eigenvector ℂ T p j q hjq (sumSquares p)
  let u : P.word a.gen ⟶ P.word a.gen := InducedCategory.homMk e
  have hu : u ≠ 0 := fun h => he ((congrArg P.eval.map h).trans (P.eval.map_zero _ _))
  have eq : u ≫ a.omega p = (sumSquares p / pivotalDimension ℂ p i.rep) • u :=
    InducedCategory.hom_ext hΩ
  have hg := P.word_mem a.gen
  have h := t.norm.comp_le hg hg hg u (a.omega p)
  rw [eq] at h
  apply le_of_mul_le_mul_right _ (t.norm.pos hg hg u hu)
  rw [mul_comm (t.norm.size (a.omega p))]
  exact (t.norm_scalar hg hg _ u).symm.le.trans h


variable {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinitePlace K)
    (hw : ∀ z : K, (w (z : ℂ) : ℝ) = v z) {δ : ℂ}
    (hp : p.IsSpherical) (hδ : δ ≠ 0) (h : a.Bounded p s δ)
    (hs : t.norm.HasWordSums) (hl : t.norm.HasScalarLifts (P.bare (obj ℂ T)))

include hw hp hδ h hs hl

theorem contractive : t.norm.size (a.omega p) ≤ 1 := by
  have ht := a.powers.trace v hw a.gen hδ h.iterates t hs hl
  let R := actionPartialTrace (P.pivot (delignePivotal ℂ T p)) (a.powers.act 0)
  have ha := P.word_mem a.left
  have hz := P.word_mem a.right
  have hg := P.word_mem a.gen
  have hX := a.powers.mem 0
  have hi := t.norm.tensor ha (t.norm.tensor hX hz)
  have ho := t.norm.tensor ha (t.norm.tensor t.norm.unit hz)
  have hr : t.norm.size (P.word a.left ◁ (R ▷ P.word a.right)) ≤ 1 := by
    rw [← id_tensorHom,t.norm.tensor_eq ha ha (t.norm.tensor hX hz) (t.norm.tensor t.norm.unit hz),
      ← tensorHom_id,t.norm.tensor_eq hX t.norm.unit hz hz]
    exact mul_le_one' (t.norm.id_le ha) (mul_le_one' ht (t.norm.id_le hz))
  rw [a.close p hp]
  exact (t.norm.comp_le hg hi hg _ _).trans (mul_le_one' (t.norm_good h.enter)
    ((t.norm.comp_le hi ho hg _ _).trans (mul_le_one' hr (t.norm_good h.exit))))

theorem powers_le (m : ℕ) : t.norm.size ((End.of (a.omega p) ^ m).asHom) ≤ 1 := by
  have hg := P.word_mem a.gen
  induction m with
  | zero => rw [pow_zero]; exact t.norm.id_le hg
  | succ m ih =>
    rw [pow_succ]
    exact (t.norm.comp_le hg hg hg (a.omega p) (End.of (a.omega p) ^ m).asHom).trans
      (mul_le_one' (a.contractive p t v hw hp hδ h hs hl) ih)

end MarkedWires
end CatLib.Frobenius.DiagonalObject
