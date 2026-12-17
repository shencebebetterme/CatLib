/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:33:19 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorPentagon

/-! # Change of bases at fusion vertices

For a fixed multiplication table the normalized gauge group is the product
of `GL(Vᶜₐᵦ)` over triples with `a ≠ 𝟙` and `b ≠ 𝟙`. On a two-vertex tree it
acts by the Kronecker product of the two vertex matrices.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §7.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open Matrix
open scoped Kronecker

namespace Slots
variable {M R : Type} [Fintype M] [DecidableEq M] [CommRing R]
    (p : M → Prop) [DecidablePred p]

/-- Extend a matrix by the identity on the unused multiplicity indices. -/
def extend (A : Matrix (Subtype p) (Subtype p) R) : Matrix M M R :=
  of fun i j => if h : p i then if k : p j then A ⟨i,h⟩ ⟨j,k⟩ else 0
    else if i = j then 1 else 0

omit [Fintype M] in
@[simp] theorem extend_one : extend p (1 : Matrix (Subtype p) (Subtype p) R) = 1 := by
  ext i j
  by_cases h : p i <;> by_cases k : p j <;>
    simp_all [extend,Matrix.one_apply,Subtype.ext_iff]
  rintro rfl
  contradiction

theorem extend_mul (A B : Matrix (Subtype p) (Subtype p) R) :
    extend p (A * B) = extend p A * extend p B := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases h : p i
  · rw [← Fintype.sum_subtype_add_sum_subtype p]
    have good (i : Subtype p) : p i.val := i.2
    have bad (i : {j // ¬p j}) : ¬p i.val := i.2
    by_cases k : p j
    · simp [extend,h,k,good,bad,Matrix.mul_apply]
    · simp [extend,h,k,good,bad]
  · rw [Finset.sum_eq_single i]
    · simp [extend,h]
    · intro l _ hl
      simp [extend,h,Ne.symm hl]
    · simp

/-- The inclusion `GL(S) → GL(M)` fixing every basis vector outside `S`. -/
def extendHom : Matrix (Subtype p) (Subtype p) R →* Matrix M M R where
  toFun := extend p
  map_one' := extend_one p
  map_mul' := extend_mul p

/-- Extending by the identity preserves the subspace and its complement. -/
theorem extend_comm (A : Matrix (Subtype p) (Subtype p) R) :
    Commute (extend p A) (diagonal fun i => if p i then 1 else 0) := by
  show _ * _ = _ * _
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases h : p i <;> by_cases k : p j <;> simp_all [extend]
  rintro rfl
  contradiction

end Slots

variable {I M : Type} [DecidableEq I] [Fintype M] [DecidableEq M] (N : Rules I M)

/-- Vertices with neither input the tensor unit. -/
abbrev GaugeVertex := {t : I × I × I // t.1 ≠ N.unit ∧ t.2.1 ≠ N.unit}

/-- The basis of `Vᶜₐᵦ` for one fusion vertex. -/
abbrev VertexSlots (t : N.GaugeVertex) :=
  {i : M // N.allows t.1.1 t.1.2.1 t.1.2.2 i}

/-- The full normalized basis-change group, with one general linear
factor for each non-unit vertex, including arbitrary multiplicities. -/
abbrev VertexGauge (R : Type) [CommRing R] :=
  (t : N.GaugeVertex) → (Matrix (N.VertexSlots t) (N.VertexSlots t) R)ˣ

variable (R : Type) [CommRing R]

/-- The projector from the common index space onto the active slots. -/
def mask (a b c : I) : Matrix M M R :=
  diagonal fun i => if N.allows a b c i then 1 else 0

/-- On a vertex with a unit input the normalized gauge acts trivially. -/
def vertexAction (a b c : I) : N.VertexGauge R →* (Matrix M M R)ˣ :=
  if h : a ≠ N.unit ∧ b ≠ N.unit then
    (Units.map (Slots.extendHom (R := R) (fun i => N.allows a b c i))).comp
      (Pi.evalMonoidHom (fun t : N.GaugeVertex => (Matrix (N.VertexSlots t) (N.VertexSlots t) R)ˣ)
        ⟨(a,b,c),h⟩)
  else 1

variable {N R} (u : N.VertexGauge R)

@[simp] theorem vertex_left (a b : I) : N.vertexAction R N.unit a b u = 1 := by
  simp [vertexAction]

@[simp] theorem vertex_right (a b : I) : N.vertexAction R a N.unit b u = 1 := by
  simp [vertexAction]

theorem vertex_comm (a b c : I) :
    Commute (N.vertexAction R a b c u).val (N.mask R a b c) := by
  unfold vertexAction
  split
  · exact Slots.extend_comm _ _
  · exact Commute.one_left _

variable (N R)

/-- Basis change on the tree `((a b)ₓ c)ᵈ`. -/
def leftGauge (a b c d x : I) : N.VertexGauge R →* (SlotPair M R)ˣ where
  toFun g := GeneralLinearGroup.kronecker (N.vertexAction R a b x g) (N.vertexAction R x c d g)
  map_one' := by
    apply Units.ext
    simp [GeneralLinearGroup.kronecker]
  map_mul' g h := by
    apply Units.ext
    simp [GeneralLinearGroup.kronecker,mul_kronecker_mul]

/-- Basis change on the tree `(a (b c)ᵧ)ᵈ`. -/
def rightGauge (a b c d y : I) : N.VertexGauge R →* (SlotPair M R)ˣ where
  toFun g := GeneralLinearGroup.kronecker (N.vertexAction R b c y g) (N.vertexAction R a y d g)
  map_one' := by
    apply Units.ext
    simp [GeneralLinearGroup.kronecker]
  map_mul' g h := by
    apply Units.ext
    simp [GeneralLinearGroup.kronecker,mul_kronecker_mul]

variable {N R}

theorem gauge_triangle (a b c : I) :
    N.leftGauge R a N.unit b c a u = N.rightGauge R a N.unit b c b u := by
  simp [leftGauge,rightGauge]


open Slots
variable [Fintype I] {F F' : Blocks I M R}

omit [DecidableEq I] in
/-- An intertwiner at every pair of trivalent trees is sufficient for
transporting the pentagon. No nonzero multiplicity or rigidity is needed. -/
theorem BlockPentagon.transport (p : BlockPentagon F)
    (U : I → I → I → Matrix M M R) (hu : ∀ a b c, IsUnit (U a b c))
    (h : ∀ a b c d x y, F' a b c d x y * (U b c y ⊗ₖ U a y d) =
      (U a b x ⊗ₖ U x c d) * F a b c d x y) : BlockPentagon F' := by
  intro a b c d e x r z t
  apply (Matrix.IsUnit.kronecker (hu c d z)
    (Matrix.IsUnit.kronecker (hu b z t) (hu a t e))).mul_left_inj.mp
  rw [Finset.sum_mul]
  have long (y : I) :
      (first (F' a b c r x y) * (last (F' a y d e r t) * first (F' b c d t y z))) *
        (U c d z ⊗ₖ (U b z t ⊗ₖ U a t e)) =
      (U a b x ⊗ₖ (U x c r ⊗ₖ U r d e)) *
        (first (F a b c r x y) * (last (F a y d e r t) * first (F b c d t y z))) := by
    rw [mul_assoc,mul_assoc,first_mul (h b c d t y z) (U a t e),
      ← mul_assoc (last _),last_mul (h a y d e r t) (U b c y),mul_assoc,
      ← mul_assoc (first _),first_mul (h a b c r x y) (U r d e),mul_assoc]
  simp_rw [long]
  rw [← Finset.mul_sum,p]
  conv_rhs =>
    rw [mul_assoc,mul_assoc,last_mul (h a b z e x t) (U c d z),
      ← mul_assoc swap,swap_mul,mul_assoc,
      ← mul_assoc (last _),last_mul (h x c d e r z) (U a b x),mul_assoc]

namespace Slots
variable {A : Type} [Monoid A] (u v w : Aˣ) (x y : A)

/-- The two-sided action `x ↦ u x v⁻¹` transports a matrix between
independently chosen source and target bases. -/
def changeBasis := u.val * x * v.inv

@[simp] theorem changeBasis_one : changeBasis 1 1 x = x := by simp [changeBasis]

theorem changeBasis_mul (s t : Aˣ) :
    changeBasis (u * s) (v * t) x = changeBasis u v (changeBasis s t x) := by
  simp [changeBasis,mul_assoc]

theorem changeBasis_intertwines : changeBasis u v x * v.val = u.val * x := by
  rw [changeBasis,mul_assoc,v.inv_val,mul_one]

theorem changeBasis_comp :
    changeBasis u v x * changeBasis v w y = changeBasis u w (x * y) := by
  change changeBasis u v x * (v.val * y * w.inv) = _
  rw [← mul_assoc,← mul_assoc,changeBasis_intertwines,changeBasis]
  simp only [mul_assoc]

theorem changeBasis_fix (h : Commute u.val x) : changeBasis u u x = x := by
  rw [changeBasis,h.eq,mul_assoc,u.val_inv,mul_one]

end Slots

/-- Change the two bases of every forward block. -/
def gaugeForward (u : N.VertexGauge R) (F : Blocks I M R) : Blocks I M R :=
  fun a b c d x y => changeBasis (N.leftGauge R a b c d x u)
    (N.rightGauge R a b c d y u) (F a b c d x y)

/-- The reverse matrix changes with the opposite two bases. -/
def gaugeBackward (u : N.VertexGauge R) (G : Blocks I M R) : Blocks I M R :=
  fun a b c d x y => changeBasis (N.rightGauge R a b c d y u)
    (N.leftGauge R a b c d x u) (G a b c d x y)

theorem BlockPentagon.gauge (p : BlockPentagon F) : BlockPentagon (gaugeForward u F) :=
  p.transport (fun a b c => (N.vertexAction R a b c u).val)
    (fun a b c => (N.vertexAction R a b c u).isUnit)
    fun a b c d x y => changeBasis_intertwines (N.leftGauge R a b c d x u)
      (N.rightGauge R a b c d y u) _

end CatLib.FusionMultiplicity.Rules
