/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, TemperleyLieb/Compose, Lemmas/TemperleyLieb/ComposeLaws, TemperleyLieb/Category, Lemmas/TemperleyLieb/TensorLaws.
-/
module

public import CatLib.TemperleyLieb.Diagram
public import CatLib.TemperleyLieb.Planarity
public import CatLib.TemperleyLieb.Generation
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import CatLib.TemperleyLieb.Stack
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Algebra.Category.AlgCat.Basic
public import CatLib.TemperleyLieb.CupCap

@[expose] public section

/-
Operations on Temperley–Lieb diagrams (identity, stacking, reflection, juxtaposition, generators)
and their linear extensions to formal combinations of diagrams with a loop value.
-/

namespace CatLib.TemperleyLieb

namespace Diagram

variable {l m n p m' n' : ℕ}

/-- The identity diagram on `n` strands: `n` vertical arcs. -/
def id (n : ℕ) : Diagram n n :=
  ⟨idPartner n, isDiagram_idPartner n⟩

/-- The diagram obtained by stacking `b` on top of `a` and removing the closed loops. -/
def comp (a : Diagram l m) (b : Diagram m p) : Diagram l p :=
  ⟨(stack a.1 b.1).1, a.2.stack b.2⟩

/-- The number of closed loops that appear when `b` is stacked on top of `a`. -/
def loops (a : Diagram l m) (b : Diagram m p) : ℕ :=
  (stack a.1 b.1).2

/-- The diagram reflected in a horizontal line. -/
def flip (a : Diagram m n) : Diagram n m :=
  ⟨flipPartner a.1, a.2.flipPartner⟩

/-- The diagram `b` placed to the right of the diagram `a`. -/
def tensor (a : Diagram m n) (b : Diagram m' n') : Diagram (m + m') (n + n') :=
  ⟨tensorPartner a.1 b.1, a.2.tensorPartner b.2⟩

/-- The diagram of the `i`-th generator on `n` strands, for `i + 1 < n`: an arc joining the bottom
points `i` and `i + 1`, an arc joining the top points `i` and `i + 1`, and vertical strands
elsewhere. -/
def cupCap (i : ℕ) (h : i + 1 < n) : Diagram n n :=
  ⟨cupCapPartner i h, isDiagram_cupCapPartner i h⟩

end Diagram

variable {k : Type*} [CommRing k] {l m n p m' n' : ℕ}

/-- Composition of formal linear combinations of diagrams with loop value `δ`, as a bilinear
map: on two diagrams `a`, `b` it is the diagram obtained by stacking `b` on top of `a`, with
each closed loop replaced by a factor `δ`.

See more: ridout-saint-aubin-temperley-lieb p.4
Convention: `compose δ x y` places `y` above `x`; the loop value `δ` is the source's `β`; the source has coefficients in `ℂ` and diagrams with the same number of points on both edges, and here the coefficients lie in any commutative ring and the numbers of points may differ. -/
noncomputable def compose (δ : k) :
    (Diagram l m →₀ k) →ₗ[k] (Diagram m p →₀ k) →ₗ[k] (Diagram l p →₀ k) :=
  Finsupp.lift _ k _ fun a => Finsupp.lift _ k _ fun b =>
    Finsupp.single (a.comp b) (δ ^ a.loops b)

/-- Reflection in a horizontal line, extended linearly to combinations of diagrams. -/
noncomputable def flipLin : (Diagram m n →₀ k) →ₗ[k] (Diagram n m →₀ k) :=
  Finsupp.lmapDomain k k Diagram.flip

/-- Juxtaposition (the tensor product of morphisms of the Temperley–Lieb category), extended
bilinearly to combinations of diagrams: on two diagrams it is their disjoint union, the second
placed to the right of the first.

See more: snyder-tingley-half-twist p.7
Convention: the points of the second argument come after those of the first, on the bottom and on the top. -/
noncomputable def tensorLin :
    (Diagram m n →₀ k) →ₗ[k] (Diagram m' n' →₀ k) →ₗ[k] (Diagram (m + m') (n + n') →₀ k) :=
  Finsupp.lift _ k _ fun a => Finsupp.lift _ k _ fun b => Finsupp.single (a.tensor b) 1

end CatLib.TemperleyLieb

/-
Laws of the diagram operations of `CatLib.TemperleyLieb.Category` and of their linear
extensions: associativity, units, reflection.
-/

namespace CatLib.TemperleyLieb

namespace Diagram

variable {l m n p q : ℕ}

/-- The pairing of a diagram is an involution without fixed points. -/
theorem isPairing (a : Diagram m n) : IsPairing a.1 ∅ :=
  ⟨a.2.1, fun w => by simpa using a.2.2.1 w⟩

/-- Two diagrams with the same pairing function are equal. -/
theorem ext {a b : Diagram m n} (h : a.1 = b.1) : a = b :=
  Subtype.ext h

/-- Stacking diagrams is associative. -/
theorem comp_assoc (a : Diagram l m) (b : Diagram m p) (c : Diagram p q) :
    (a.comp b).comp c = a.comp (b.comp c) :=
  Subtype.ext (stack_assoc a.isPairing b.isPairing c.isPairing).2

/-- The loops closed when three diagrams are stacked do not depend on the order of stacking. -/
theorem loops_assoc (a : Diagram l m) (b : Diagram m p) (c : Diagram p q) :
    a.loops b + (a.comp b).loops c = b.loops c + a.loops (b.comp c) :=
  (stack_assoc a.isPairing b.isPairing c.isPairing).1

/-- The identity diagram is a left unit for stacking. -/
theorem id_comp (a : Diagram l m) : (Diagram.id l).comp a = a :=
  Subtype.ext (stack_idPartner_left a.isPairing).2

/-- The identity diagram is a right unit for stacking. -/
theorem comp_id (a : Diagram l m) : a.comp (Diagram.id m) = a :=
  Subtype.ext (stack_idPartner_right a.isPairing).2

/-- Stacking on the identity diagram closes no loop. -/
theorem loops_id_left (a : Diagram l m) : (Diagram.id l).loops a = 0 :=
  (stack_idPartner_left a.isPairing).1

/-- Stacking the identity diagram on a diagram closes no loop. -/
theorem loops_id_right (a : Diagram l m) : a.loops (Diagram.id m) = 0 :=
  (stack_idPartner_right a.isPairing).1

/-- Reflection reverses the order of stacking. -/
theorem flip_comp (a : Diagram l m) (b : Diagram m p) : (a.comp b).flip = b.flip.comp a.flip :=
  Subtype.ext (stack_flipPartner a.isPairing b.isPairing).2.symm

/-- Reflection keeps the number of closed loops. -/
theorem loops_flip (a : Diagram l m) (b : Diagram m p) : b.flip.loops a.flip = a.loops b :=
  (stack_flipPartner a.isPairing b.isPairing).1

/-- Reflecting twice gives the diagram back. -/
theorem flip_flip (a : Diagram m n) : a.flip.flip = a := by
  apply Subtype.ext
  funext w
  simp [flip, flipPartner]

/-- The identity diagram is its own reflection. -/
theorem flip_id (n : ℕ) : (Diagram.id n).flip = Diagram.id n := by
  apply Subtype.ext
  funext w
  rcases w with w | w <;> rfl

end Diagram

variable {k : Type*} [CommRing k] {l m n p q : ℕ}

/-- Composition of two diagrams with coefficients. -/
theorem compose_single_single (δ : k) (a : Diagram l m) (b : Diagram m p) (r s : k) :
    compose δ (Finsupp.single a r) (Finsupp.single b s) =
      Finsupp.single (a.comp b) (r * s * δ ^ a.loops b) := by
  simp [compose, mul_assoc]

/-- Composition of linear combinations of diagrams is associative. -/
theorem compose_assoc (δ : k) (x : Diagram l m →₀ k) (y : Diagram m p →₀ k)
    (z : Diagram p q →₀ k) : compose δ (compose δ x y) z = compose δ x (compose δ y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
    | single b s =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
      | single c t =>
        rw [compose_single_single, compose_single_single, compose_single_single,
          compose_single_single, Diagram.comp_assoc]
        congr 1
        have := Diagram.loops_assoc a b c
        calc r * s * δ ^ a.loops b * t * δ ^ (a.comp b).loops c
            = r * s * t * δ ^ (a.loops b + (a.comp b).loops c) := by rw [pow_add]; ring
          _ = r * s * t * δ ^ (b.loops c + a.loops (b.comp c)) := by rw [this]
          _ = r * (s * t * δ ^ b.loops c) * δ ^ a.loops (b.comp c) := by rw [pow_add]; ring

/-- The identity diagram is a left unit for composition. -/
theorem compose_id_left (δ : k) (x : Diagram l m →₀ k) :
    compose δ (Finsupp.single (Diagram.id l) 1) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    rw [compose_single_single, Diagram.id_comp, Diagram.loops_id_left]
    simp

/-- The identity diagram is a right unit for composition. -/
theorem compose_id_right (δ : k) (x : Diagram l m →₀ k) :
    compose δ x (Finsupp.single (Diagram.id m) 1) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    rw [compose_single_single, Diagram.comp_id, Diagram.loops_id_right]
    simp

/-- Reflection of a diagram with a coefficient. -/
theorem flipLin_single (a : Diagram m n) (r : k) :
    flipLin (Finsupp.single a r) = Finsupp.single a.flip r := by
  simp [flipLin]

/-- Reflection reverses composition. -/
theorem flipLin_compose (δ : k) (x : Diagram l m →₀ k) (y : Diagram m p →₀ k) :
    flipLin (compose δ x y) = compose δ (flipLin y) (flipLin x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
    | single b s =>
      rw [compose_single_single, flipLin_single, flipLin_single, flipLin_single,
        compose_single_single, Diagram.flip_comp, Diagram.loops_flip, mul_comm s r]

/-- Reflecting twice is the identity. -/
theorem flipLin_flipLin (x : Diagram m n →₀ k) : flipLin (flipLin x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r => rw [flipLin_single, flipLin_single, Diagram.flip_flip]

end CatLib.TemperleyLieb

/-
The Temperley–Lieb category with a loop value, and the Temperley–Lieb algebras as its
endomorphism rings.
-/

namespace CatLib.TemperleyLieb

open CategoryTheory

universe u

/-- The Temperley–Lieb category over a commutative ring `k` with loop value `δ`. Its objects are
the natural numbers; a morphism from `m` to `n` is a formal `k`-linear combination of diagrams
with `m` points on the bottom and `n` points on the top; the identity of `n` is the diagram of
`n` vertical strands; composition stacks diagrams and replaces each closed loop by `δ`.

See more: kuperberg-spiders p.6
Convention: the object `n` is a row of `n` points; in `f ≫ g` the diagrams of `g` are placed above those of `f`; the loop value `δ` is the parameter `a` of the source's spider, and the coefficients lie in any commutative ring `k`. -/
noncomputable def TLCat (k : Type u) [CommRing k] (δ : k) : Cat.{u, 0} :=
  @Cat.of ℕ
    { Hom := fun m n => Diagram m n →₀ k
      id := fun n => Finsupp.single (Diagram.id n) 1
      comp := fun f g => compose δ f g
      id_comp := compose_id_left δ
      comp_id := compose_id_right δ
      assoc := compose_assoc δ }

/-- The natural number `n` as an object of the Temperley–Lieb category. -/
def TLCat.obj (k : Type u) [CommRing k] (δ : k) (n : ℕ) : TLCat k δ :=
  n

variable {k : Type u} [CommRing k] {δ : k}

noncomputable instance : Preadditive (TLCat k δ) where
  homGroup m n := (Finsupp.instAddCommGroup : AddCommGroup (Diagram m n →₀ k))
  add_comp := fun m n p (f f' : Diagram m n →₀ k) (g : Diagram n p →₀ k) =>
    LinearMap.map_add₂ (compose _) f f' g
  comp_add := fun m n p (f : Diagram m n →₀ k) (g g' : Diagram n p →₀ k) =>
    map_add (compose _ f) g g'

noncomputable instance : Linear k (TLCat k δ) where
  homModule m n := (Finsupp.module (Diagram m n) k : Module k (Diagram m n →₀ k))
  smul_comp := fun m n p (r : k) (f : Diagram m n →₀ k) (g : Diagram n p →₀ k) =>
    LinearMap.map_smul₂ (compose _) r f g
  comp_smul := fun m n p (f : Diagram m n →₀ k) (r : k) (g : Diagram n p →₀ k) =>
    map_smul (compose _ f) r g

/-- The Temperley–Lieb algebra on `n` strands over `k` with loop value `δ`: the endomorphism
algebra of `n` in the Temperley–Lieb category. Its elements are the formal `k`-linear
combinations of diagrams with `n` points on the bottom and `n` points on the top; the product
stacks diagrams and replaces each closed loop by `δ`, and the unit is the diagram of `n`
vertical strands.

See more: ridout-saint-aubin-temperley-lieb p.4
Convention: in a product `x * y` the diagrams of `x` are placed above those of `y`, where the source draws them from left to right; the ground field `ℂ` of the source is any commutative ring `k`, and `n = 0` is allowed. -/
noncomputable def TL (k : Type u) [CommRing k] (δ : k) (n : ℕ) : AlgCat.{u} k :=
  AlgCat.of k (End (TLCat.obj k δ n))

end CatLib.TemperleyLieb

/-
Laws of juxtaposition of Temperley–Lieb diagrams and of its bilinear extension: interchange
with stacking, identities.
-/

namespace CatLib.TemperleyLieb

namespace Diagram

variable {l m p l' m' p' : ℕ}

/-- Interchange law for diagrams: stacking two juxtapositions gives the juxtaposition of the
two stacks. -/
theorem tensor_comp (a : Diagram l m) (b : Diagram m p) (a' : Diagram l' m') (b' : Diagram m' p') :
    (a.tensor a').comp (b.tensor b') = (a.comp b).tensor (a'.comp b') :=
  Subtype.ext (stack_tensorPartner a.isPairing b.isPairing a'.isPairing b'.isPairing).2

/-- The loops closed when two juxtapositions are stacked are those closed in the two halves. -/
theorem loops_tensor (a : Diagram l m) (b : Diagram m p) (a' : Diagram l' m') (b' : Diagram m' p') :
    (a.tensor a').loops (b.tensor b') = a.loops b + a'.loops b' :=
  (stack_tensorPartner a.isPairing b.isPairing a'.isPairing b'.isPairing).1

/-- Identity diagrams side by side form an identity diagram. -/
theorem tensor_id (a b : ℕ) : (Diagram.id a).tensor (Diagram.id b) = Diagram.id (a + b) :=
  Subtype.ext (tensorPartner_idPartner a b)

end Diagram

variable {k : Type*} [CommRing k] {l m n p l' m' n' p' : ℕ}

/-- Juxtaposition of two diagrams with coefficients. -/
theorem tensorLin_single_single (a : Diagram m n) (b : Diagram m' n') (r s : k) :
    tensorLin (Finsupp.single a r) (Finsupp.single b s) = Finsupp.single (a.tensor b) (r * s) := by
  simp [tensorLin]

/-- Interchange law: composing two juxtapositions gives the juxtaposition of the two
composites. -/
theorem compose_tensorLin (δ : k) (x : Diagram l m →₀ k) (y : Diagram m p →₀ k)
    (x' : Diagram l' m' →₀ k) (y' : Diagram m' p' →₀ k) :
    compose δ (tensorLin x x') (tensorLin y y') =
      tensorLin (compose δ x y) (compose δ x' y') := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
    | single b s =>
      induction x' using Finsupp.induction_linear with
      | zero => simp
      | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
      | single a' r' =>
        induction y' using Finsupp.induction_linear with
        | zero => simp
        | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
        | single b' s' =>
          rw [tensorLin_single_single, tensorLin_single_single, compose_single_single,
            compose_single_single, compose_single_single, tensorLin_single_single,
            Diagram.tensor_comp, Diagram.loops_tensor, pow_add]
          congr 1
          ring

/-- The juxtaposition of two identity morphisms is an identity morphism. -/
theorem tensorLin_id_id (a b : ℕ) :
    tensorLin (Finsupp.single (Diagram.id a) (1 : k)) (Finsupp.single (Diagram.id b) 1) =
      Finsupp.single (Diagram.id (a + b)) 1 := by
  rw [tensorLin_single_single, Diagram.tensor_id, mul_one]

end CatLib.TemperleyLieb
