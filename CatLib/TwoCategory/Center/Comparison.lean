/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:52:09 +08:00
-/
module

public import CatLib.TwoCategory.Center.Prism
public import Mathlib.Tactic.Group

/-! # The relative center of a scalar categorical group

Objects of the ambient strict 2-category are elements of a group G.
There are only identity 1-cells and their 2-automorphisms form an
abelian group K. Both compositions and tensor of scalars are addition.

For `r : H →* G` a half-braiding consists of `z * r a = r a * z` for
every a, and a normalized scalar comparison for each pair of crossings.
Its pentagon is exactly the cocycle law. A two-sided module endofunctor
of the regular (G,H)-module has an equivariant object map and a scalar
composition constraint at each point of the action groupoid.

We work before additive or condensation completion. Compare Décoppet,
*Drinfeld Centers and Morita Equivalence Classes of Fusion 2-Categories*,
§2.3, for the corresponding comparison in the semisimple setting.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {G H J K : Type*} [Group G] [Group H] [Group J] [AddCommGroup K]
  (r : H →* G)

/-- An object supporting a crossing with every `r a`. -/
abbrev Central := {z : G // ∀ a : H, z * r a = r a * z}

/-- Equivariance on objects is necessary since a component 1-cell
between two objects can exist only if they agree. -/
@[ext] structure RegularMap where
  obj : G → G
  left (a x : G) : obj (a * x) = a * obj x
  right (x : G) (b : H) : obj (x * r b) = obj x * r b

/-- Evaluation at the group unit and its explicit inverse `x ↦ x*z`. -/
def atUnit : RegularMap r ≃ Central r where
  toFun F := ⟨F.obj 1, fun a => by
    rw [← F.right, ← F.left, one_mul, mul_one]⟩
  invFun z := {
    obj := fun x => x * z.val
    left := fun a x => mul_assoc a x _
    right := fun x b => by rw [mul_assoc, ← z.property, mul_assoc] }
  left_inv F := by
    apply RegularMap.ext
    funext x
    change x * F.obj 1 = F.obj x
    rw [← F.left, mul_one]
  right_inv z := Subtype.ext (one_mul _)

/-- The right action of the two factors on a regular object. -/
def act (x : G) (h : G × H) : G := h.1⁻¹ * x * r h.2

@[simp] theorem act_one (x : G) : act r x 1 = x := by
  simp [act]

theorem act_mul (x : G) (u v : G × H) : act r x (u * v) = act r (act r x u) v := by
  simp [act, mul_assoc]

theorem RegularMap.act_eq (F : RegularMap r) (x : G) (h : G × H) :
    F.obj (act r x h) = act r (F.obj x) h := by
  rw [act, F.right, F.left, act]

/-- The unique pair with second coordinate `a` carrying `i` to `j`. -/
def arrow (i j : G) (a : H) : G × H := (i * r a * j⁻¹, a)

@[simp] theorem act_arrow (i j : G) (a : H) : act r i (arrow r i j a) = j := by
  simp [act, arrow, mul_assoc]

@[simp] theorem arrow_act (i : G) (u : G × H) :
    arrow r i (act r i u) u.2 = u := by
  apply Prod.ext
  · change i * r u.2 * (u.1⁻¹ * i * r u.2)⁻¹ = _
    group
  · rfl

@[simp] theorem arrow_id (i : G) : arrow r i i 1 = 1 := by
  simp [arrow]

theorem arrow_comp (i j k : G) (a b : H) :
    arrow r i j a * arrow r j k b = arrow r i k (a * b) := by
  apply Prod.ext
  · simp [arrow, mul_assoc]
  · rfl

/-- At the unit the stabilizer is the graph of the structure map. -/
theorem arrow_unit (a : H) : arrow r 1 1 a = (r a, a) := by simp [arrow]

/-- Scalar relative half-braidings, their coherent 1-cells and 2-cells. -/
abbrev Relative (K : Type*) [AddCommGroup K] := Twist Unit H K (Central r)

/-- The two-sided endofunctor 2-category in action groupoid coordinates.
An arrow `i → j` labeled `a` stands for the pair `arrow r i j a`. -/
abbrev BimoduleEnd (K : Type*) [AddCommGroup K] := Twist G H K (RegularMap r)

/-- The absolute center uses every object of G as a test object. -/
abbrev Z₁ (G K : Type*) [Group G] [AddCommGroup K] := Relative (MonoidHom.id G) K

/-- Relative center comparison. Its functor evaluates the module endofunctor
at 1 and restricts the module compositor to the stabilizer pairs. -/
def relativeComparison (K : Type*) [AddCommGroup K] :
    Biequivalence (BimoduleEnd r K) (Relative r K) :=
  ⟨evaluate 1 (atUnit r), evaluate_isBiequivalence 1 (atUnit r)⟩

/-- Absolute specialization of the relative center comparison. -/
def centerComparison (G K : Type*) [Group G] [AddCommGroup K] :
    Biequivalence (BimoduleEnd (MonoidHom.id G) K) (Z₁ G K) :=
  relativeComparison _ _

/-- Build a two-sided functor from the half-braiding. -/
def toEnd : Relative r K ⥤ᵖ BimoduleEnd r K := inflate G (atUnit r)

/-- The comparison followed by extension recovers the endofunctor up to
an explicit equivalence with components given by the prism formula. -/
def endRoundTrip (F : BimoduleEnd r K) :
    Bicategory.Equivalence F ((toEnd r).obj ((relativeComparison r K).functor.obj F)) :=
  (prism 1 (atUnit r) F).equivalence

theorem centerRoundTrip (X : Relative r K) :
    (relativeComparison r K).functor.obj ((toEnd r).obj X) = X := by
  apply Twist.ext
  · exact (atUnit r).apply_symm_apply X.label
  · funext i j k a b
    cases i
    cases j
    cases k
    rfl

/-- Restriction of half-braidings along a group homomorphism. -/
def restrict (f : J →* H) : Relative r K ⥤ᵖ Relative (r.comp f) K :=
  pull id f (fun z => ⟨z.val, fun a => z.property (f a)⟩)

end CatLib.TwoCategory.HigherCenter
