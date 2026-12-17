/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 15:46:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParityGenerators
public import CatLib.CategoryTheory.Semisimple.FramedSemisimple

/-! # The parity-graded fusion category of an admissible exchange corner -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Exchange
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    {D : Cut ℂ A}
local notation "L" => LinearTensorProduct ℂ A A
local notation "P" => Pair D

namespace Admissible
variable (d : Admissible D)

abbrev smallGenerators :=
  Semisimple.Framed.reindex (Pair.generators d) (equivShrink.{0} (Pair.Labels D)).symm

@[instance_reducible] def fusion : FusionCategory ℂ (Mat_ P) := by
  letI := Pair.rigid (D := D) (fun x => reversePairing
    (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) x).some) d.dual
  letI : Simple (𝟙_ P).val.left := d.first
  letI : Simple (𝟙_ P).val.right := d.second
  letI : Finite (Shrink.{0} (Pair.Labels D)) := Finite.of_equiv _ (equivShrink.{0} (Pair.Labels D))
  exact d.smallGenerators.fusion (Pair.scalars (𝟙_ P))

/-- The cut parity corner, including inhomogeneous sums. -/
def Total (_ : Admissible D) := Mat_ P

instance : Category.{0} d.Total := inferInstanceAs (Category.{0} (Mat_ P))
instance : FusionCategory ℂ d.Total := d.fusion

def incl : P ⥤ d.Total := Mat_.embedding P

instance : d.incl.Additive := inferInstanceAs (Mat_.embedding P).Additive
instance : d.incl.Linear ℂ := inferInstanceAs ((Mat_.embedding P).Linear ℂ)
instance : d.incl.Monoidal := inferInstanceAs (Mat_.embedding P).Monoidal
instance : d.incl.Full := inferInstanceAs (Mat_.embedding P).Full
instance : d.incl.Faithful := inferInstanceAs (Mat_.embedding P).Faithful

def equiv : Pair.Labels D ≃ SimpleClass d.Total :=
  (equivShrink.{0} (Pair.Labels D)).trans d.smallGenerators.simpleEquiv

instance : Fintype (SimpleClass d.Total) :=
  letI := Fintype.ofFinite (Pair.Labels D)
  Fintype.ofEquiv _ d.equiv

def repIso (i : Pair.Labels D) : (d.equiv i).rep ≅ d.incl.obj (Pair.label i) :=
  d.smallGenerators.repIso (equivShrink.{0} _ i) ≪≫
    d.incl.mapIso (eqToIso (congrArg Pair.label ((equivShrink.{0} _).symm_apply_apply i)))

def liftIso (i : SimpleClass d.Total) :
    i.rep ≅ d.incl.obj (Pair.label (d.equiv.symm i)) :=
  eqToIso (congrArg SimpleClass.rep (d.equiv.apply_symm_apply i).symm) ≪≫ d.repIso _

def sign (g : Bool) : ℤˣ := if g then -1 else 1

theorem sign_mul (g h : Bool) : sign (g ^^ h) = sign g * sign h := by
  cases g <;> cases h <;> simp [sign]

def grading : FusionGrading ℂ d.Total ℤˣ :=
  FusionGrading.ofGenerators d.incl (fun X => sign X.deg)
    (fun f h => Pair.off (fun e => h (congrArg sign e)) f)
    (fun X Y => sign_mul X.deg Y.deg)
    (fun i => Pair.label (d.equiv.symm i)) d.liftIso

theorem degree (i : Pair.Labels D) :
    d.grading.degree (d.equiv i) = sign i.val.1 := by
  change sign (Pair.label (d.equiv.symm (d.equiv i))).deg = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- An odd pair of simple objects makes the exchange grading faithful. -/
theorem faithful {x y : SimpleClass A} (h : D.allowed true ⟨x.rep,y.rep⟩) :
    d.grading.IsFaithful := by
  intro g
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact ⟨fusionUnitClass ℂ,d.grading.degree_unit⟩
  · exact ⟨d.equiv ⟨(true,x,y),h⟩,d.degree _⟩

end Admissible
end CatLib.Frobenius.Exchange
