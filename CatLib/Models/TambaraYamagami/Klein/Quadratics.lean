/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:06:10 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Klein.Forms
public import CatLib.Classification.Modular.Pointed.Labels

/-! # The five quadratic forms on the Klein four-group

Encode the values in fourth roots of unity as exponents modulo four.
For each polar form the four refinements are its four translates.
Reducing these by isometry gives two alternating and three diagonal
types. The sign of the imaginary Gauss sum distinguishes the two
definite diagonal types. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Klein
open Bicharacter IsSymmetricBicharacter
open _root_.TambaraYamagami (signChar signChar_one)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

def quarter (a : ZMod 4) := LowRankPointed.root a

theorem quarter_add (a b : ZMod 4) : quarter (a+b) = quarter a * quarter b :=
  LowRankPointed.root_add a b

theorem quarter_zero : quarter 0 = 1 := LowRankPointed.root_zero

theorem quarter_eq_cyclic (a : ZMod 4) : quarter a = cyclicBicharacter 4 a 1 := by
  apply Units.ext
  rw [coe_cyclicBicharacter_eq_stdAddChar,mul_one]
  rfl

theorem quarter_one : (quarter 1 : ℂ) = Complex.I := by
  rw [quarter_eq_cyclic,coe_cyclicBicharacter,show (1 : ZMod 4).val = 1 by decide]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

theorem quarter_two : (quarter 2 : ℂ) = -1 := by
  rw [show (2 : ZMod 4) = 1+1 by decide,quarter_add,Units.val_mul,quarter_one,Complex.I_mul_I]

theorem quarter_three : (quarter 3 : ℂ) = -Complex.I := by
  rw [show (3 : ZMod 4) = 2+1 by decide,quarter_add,Units.val_mul,quarter_one,quarter_two,neg_one_mul]

def double (x : ZMod 2) : ZMod 4 := if x=0 then 0 else 2

theorem quarter_double (x : ZMod 2) : quarter (double x) = signChar ℂ x := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h x with rfl | rfl
  · simp [double,quarter_zero]
  · exact Units.ext (by simp [double,signChar_one,quarter_two])

/-- Names indicate the polar form and signs on the standard ordered basis. -/
inductive Shape | Hplus | Hminus | Iplus | Imixed | Iminus
  deriving DecidableEq,Fintype

def Shape.form : Shape → Form
  | Hplus | Hminus => .hyperbolic
  | _ => .diagonal

/-- Index of the same underlying quadratic form in the low-rank
pointed tables. No spherical sign is needed for the refinement. -/
def Shape.index : Shape → ℕ
  | Hplus => 0
  | Hminus => 1
  | Iplus => 2
  | Imixed => 3
  | Iminus => 4

def Shape.coordinates (s : Shape) := LowRankPointed.Shape.kleinRow s.index 0

/-- Exponents on the three nonzero vectors in the order e₁, e₂, e₁+e₂. -/
def Shape.values (s : Shape) : ZMod 4 × ZMod 4 × ZMod 4 :=
  (s.coordinates.1,s.coordinates.2.1,s.coordinates.2.2.1)

def Shape.table (s : Shape) (x : K) : ZMod 4 :=
  (LowRankPointed.Klein.table s.coordinates).q (Multiplicative.ofAdd x)

theorem Shape.polarization :
    ∀ s : Shape, ∀ x y, s.table (x+y) =
      double (s.form.matrix x y) + (s.table x + s.table y) := by decide +kernel

def Shape.refinement (s : Shape) : Refinements s.form.pairing :=
  ⟨fun x => quarter (s.table x),by
    intro x y
    dsimp only
    rw [polarization,quarter_add,quarter_add,quarter_double]
    rfl⟩

def Form.base : (f : Form) → Refinements f.pairing
  | hyperbolic => Shape.Hplus.refinement
  | diagonal => Shape.Iplus.refinement

def Form.baseTable : Form → K → ZMod 4
  | hyperbolic => Shape.Hplus.table
  | diagonal => Shape.Iplus.table

theorem Form.base_apply (f : Form) (x : K) : f.base.val x = quarter (f.baseTable x) := by
  cases f <;> rfl

private theorem shifts :
    ∀ f : Form, ∀ t : K, ∃ s : Shape, ∃ j : Fin 6, s.form = f ∧
      (∀ x y, s.form.matrix (changeBasis j x) (changeBasis j y) = f.matrix x y) ∧
        ∀ x, s.table (changeBasis j x) = double (f.matrix t x) + f.baseTable x := by
  decide +kernel

/-- Reduction by isometries of a specified canonical polar form. -/
theorem shape_of_refinement (f : Form) (q : Refinements f.pairing) :
    ∃ s : Shape, ∃ u : K ≃+ K, (∀ x y, s.form.pairing (u x) (u y) = f.pairing x y) ∧
      ∀ x, s.refinement.val (u x) = q.val x := by
  obtain ⟨t,rfl⟩ := (parameters f.pairing f.base).surjective q
  obtain ⟨s,j,_,h,m⟩ := shifts f t
  refine ⟨s,change j,fun x y => congrArg (signChar ℂ) (h x y),fun x => ?_⟩
  change quarter (s.table (changeBasis j x)) = f.pairing t x * f.base.val x
  rw [m,quarter_add,quarter_double,Form.base_apply]
  rfl

/-- The five unnormalized Gauss sums, with the polar form retained. -/
def Shape.gauss : Shape → ℂ
  | Hplus | Imixed => 2
  | Hminus => -2
  | Iplus => 2 * Complex.I
  | Iminus => -(2 * Complex.I)

theorem Shape.sum (s : Shape) : ∑ x, (s.refinement.val x : ℂ) = s.gauss := by
  have u : (Finset.univ : Finset K) = {0,e₁,e₂,e₁+e₂} := by decide
  have w : ∑ x, (s.refinement.val x : ℂ) = (quarter 0 : ℂ) + ((quarter s.values.1 : ℂ) +
      ((quarter s.values.2.1 : ℂ) + (quarter s.values.2.2 : ℂ))) := by
    rw [u,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),Finset.sum_singleton]
    rfl
  rw [w]
  cases s <;> simp only [gauss,values,coordinates,index,LowRankPointed.Shape.kleinRow,quarter_zero,Units.val_one,quarter_one,quarter_two,
    quarter_three] <;> ring

/-- The underlying pointed label uses the identical quadratic form. -/
def Shape.label (s : Shape) : LowRankPointed.Label :=
  ⟨.kleinFour,⟨s.index,by cases s <;> decide +kernel⟩⟩

theorem Shape.refinement_label (s : Shape) (x : K) :
    s.refinement.val x = s.label.form.q (Multiplicative.ofAdd x) := rfl

theorem Shape.label_injective : Function.Injective Shape.label := by
  intro s t h
  have hi : s.index = t.index :=
    congrArg (fun a : LowRankPointed.Label => a.2.val) h
  cases s <;> cases t <;> first | rfl | contradiction

theorem Shape.eq_of_isometry {s t : Shape} (u : K ≃+ K)
    (_h : ∀ x y, t.form.pairing (u x) (u y) = s.form.pairing x y)
    (w : ∀ x, t.refinement.val (u x) = s.refinement.val x) : s = t := by
  let v : LowRankPointed.Klein ≃* LowRankPointed.Klein := AddEquiv.toMultiplicative u
  have a : s.label.Describes t.label.form :=
    ⟨v,fun x => w (show LowRankPointed.Klein from x).toAdd⟩
  have b : t.label.Describes t.label.form := ⟨MulEquiv.refl _,fun _ => rfl⟩
  exact label_injective (a.unique b)

end CatLib.TambaraYamagami.Klein
