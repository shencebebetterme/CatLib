/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:04:09 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.ChangeMarking
public import CatLib.FusionCategory.Fermionic.Zesting.Closure
public import CatLib.FusionCategory.Fermionic.Classes
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Zesting on equivalence classes of marked modular closures -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {B : SuperWitt.Model ℂ}

/-- The marking is remembered up to monoidal natural isomorphism.
The unitary structure and positive ribbon need only exist. -/
structure Marked (B : SuperWitt.Model ℂ) where
  X : Witt.Model ℂ
  i : LinearBraidedEmbedding ℂ B.C X.C
  minimal : SuperWitt.IsMinimalExtension B X i
  unitary : HasUnitary X
  positive : IsPseudoUnitary X.C

namespace Marked
variable (M : Marked B)

/-- Retain the embedding and forget the unitarity and positivity witnesses. -/
def toExtension : Extension B := ⟨M.X, M.i, M.minimal⟩

def setoid (B : SuperWitt.Model ℂ) : Setoid (Marked B) :=
  Setoid.comap toExtension (TensorCategory.MinimalExtension.setoid B.C)

abbrev Classes (B : SuperWitt.Model ℂ) := Quotient (setoid B)
def cls : Classes B := Quotient.mk _ M

def forget : Classes B → Extension.Classes B :=
  Quotient.map toExtension (fun _ _ h => h)

@[simp] theorem forget_cls : forget M.cls = M.toExtension.cls := rfl

theorem forget_injective : Function.Injective (forget (B := B)) := by
  intro x y
  induction x using Quotient.ind with | _ M => ?_
  induction y using Quotient.ind with | _ N => ?_
  exact fun h => Quotient.sound (Extension.cls_eq_iff.mp h)

def step : Marked B where
  X := model M.i
  i := marking M.i
  minimal := Zest.minimal M.i M.minimal
  unitary := by
    obtain ⟨c,u⟩ := M.unitary
    exact ⟨(Zest.unitary M.i).cstar,(Zest.unitary M.i).unitaryMonoidal⟩
  positive := pseudoUnitary M.i M.minimal M.positive

def zest : Classes B → Classes B := Quotient.map step
  (fun M N h => respects_marking M.i N.i h)

theorem zest_cls : zest M.cls = M.step.cls := rfl

def ribbon : RibbonStructure M.X.C := (pseudoUnitary_iff_positiveRibbon.mp M.positive).choose
theorem pos : PositiveRibbon M.ribbon := (pseudoUnitary_iff_positiveRibbon.mp M.positive).choose_spec

def scalar : ℂ :=
  letI := SimpleClass.fintype ℂ M.X.C
  multiplicativeCentralCharge M.ribbon

theorem scalar_eq [Fintype (SimpleClass M.X.C)] : M.scalar = multiplicativeCentralCharge M.ribbon := by
  unfold scalar
  congr 1
  exact Subsingleton.elim _ _

def invariant : Classes B → ℂ := Quotient.lift scalar (by
  intro M N h
  obtain ⟨e,_⟩ := (show M.i.Over N.i from h)
  let := SimpleClass.fintype ℂ M.X.C
  let := SimpleClass.fintype ℂ N.X.C
  rw [M.scalar_eq,N.scalar_eq]
  exact M.pos.charge_eq N.pos e)

theorem invariant_ne (a : Classes B) : invariant a ≠ 0 := by
  induction a using Quotient.ind with
  | _ M =>
    change M.scalar ≠ 0
    let := SimpleClass.fintype ℂ M.X.C
    rw [M.scalar_eq,← norm_ne_zero_iff,multiplicativeCentralCharge_norm _
      (M.ribbon.isModular_iff_isMugerNondegenerate.mpr M.X.nd)]
    exact one_ne_zero

theorem invariant_zest (a : Classes B) : invariant (zest a) = (phase : ℂ) * invariant a := by
  induction a using Quotient.ind with
  | _ M =>
    change M.step.scalar = _ * M.scalar
    let := SimpleClass.fintype ℂ M.X.C
    let := SimpleClass.fintype ℂ M.step.X.C
    rw [M.step.scalar_eq,M.scalar_eq]
    exact charge M.i M.minimal M.pos M.step.pos

theorem invariant_iterate (n : ℕ) (a : Classes B) :
    invariant (zest^[n] a) = (phase : ℂ) ^ n * invariant a := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',invariant_zest,ih,pow_succ',mul_assoc]

theorem primitive : IsPrimitiveRoot (phase : ℂ) 8 := by
  have e := Complex.isPrimitiveRoot_exp 8 (by decide)
  convert e using 2
  change Complex.exp _ = _
  congr 1
  push_cast
  ring

theorem eight_distinct (a : Classes B) :
    Function.Injective (fun n : Fin 8 => zest^[n.val] a) := by
  intro m n h
  have eq := congrArg invariant h
  dsimp only at eq
  rw [invariant_iterate,invariant_iterate] at eq
  exact Fin.ext (primitive.pow_inj m.isLt n.isLt (mul_right_cancel₀ (invariant_ne a) eq))

end Marked
end CatLib.Fermionic.Zest
