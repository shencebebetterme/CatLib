/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:43:23 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.Identity
public import Mathlib.Algebra.Group.MinimalAxioms

/-! # Multiplication on second cohomology

Davydov §4. Multiplication of automorphisms induces composition of tensorators
on the set of isomorphism classes. No commutativity of this group is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable {A : TensorReassociation C} [A.Coherent]

/-- Pass from a cocycle to its gauge class. -/
def classOf (a : twoCycles A) : hTwo (identity A) := Quotient.mk _ a

theorem classOf_eq (a b : twoCycles A) :
    classOf a = classOf b ↔ Gauge (outside A (𝟭 C)) (merge (identity A)) a.val b.val :=
  Quotient.eq

instance : Mul (hTwo (identity A)) :=
  ⟨Quotient.map₂ (sa := gaugeSetoid (outside A (𝟭 C)) (merge (identity A))
      (fun x : twoCycles A => x.val))
    (fun a b : twoCycles A => a * b) fun _ _ h _ _ k =>
      gauge_mul _ _ (outside_central A) (merge_central A) h k⟩

instance : One (hTwo (identity A)) := ⟨classOf (1 : twoCycles A)⟩

instance : Inv (hTwo (identity A)) :=
  ⟨fun a => classOf ((Quotient.out a : twoCycles A)⁻¹)⟩

theorem classOf_mul (a b : twoCycles A) :
    classOf (a * b) = classOf a * classOf b := rfl

instance : Group (hTwo (identity A)) := Group.ofRightAxioms
  (fun a b c => Quotient.inductionOn₃ a b c fun (x y z : twoCycles A) =>
    congrArg classOf (mul_assoc x y z))
  (fun a => Quotient.inductionOn a fun (x : twoCycles A) => congrArg classOf (mul_one x))
  (fun a => by
    change a * classOf ((Quotient.out a : twoCycles A)⁻¹) = classOf (1 : twoCycles A)
    exact (congrArg (· * classOf ((Quotient.out a : twoCycles A)⁻¹))
      (Quotient.out_eq a).symm).trans (congrArg classOf (mul_inv_cancel (Quotient.out a : twoCycles A))))

/-- The group quotient map. -/
def toSecond : twoCycles A →* hTwo (identity A) where
  toFun := classOf
  map_one' := rfl
  map_mul' := classOf_mul

theorem toSecond_surjective (A : TensorReassociation C) [A.Coherent] :
    Function.Surjective (toSecond (A := A)) :=
  fun a => ⟨Quotient.out a, Quotient.out_eq a⟩

omit [A.Coherent] in
/-- Composition in coordinates relative to the identity constraint. -/
theorem tensorDiff_comp (p q : A.Comparison A (𝟭 C)) :
    tensorDiff (identity A) (q.comp p) = tensorDiff (identity A) p * tensorDiff (identity A) q := by
  apply aut_ext
  rintro ⟨X,Y⟩
  change 𝟙 _ ≫ (q.μ X Y).inv ≫ (p.μ X Y).inv =
    (𝟙 _ ≫ (q.μ X Y).inv) ≫ 𝟙 _ ≫ (p.μ X Y).inv
  simp

/-- Send a tensorator on the identity to its class. -/
def second (p : A.Comparison A (𝟭 C)) : hTwo (identity A) :=
  hTwoEquiv (identity A) (Quotient.mk _ p)

theorem second_eq (p q : A.Comparison A (𝟭 C)) :
    second p = second q ↔ ∃ a, Intertwines p q a :=
  (hTwoEquiv (identity A)).injective.eq_iff.trans Quotient.eq

theorem second_surjective (A : TensorReassociation C) [A.Coherent] :
    Function.Surjective (second (A := A)) := by
  intro a
  obtain ⟨b,rfl⟩ := (hTwoEquiv (identity A)).surjective a
  exact ⟨b.out, congrArg (hTwoEquiv (identity A)) b.out_eq⟩

private def asCycle (x : {a // TwoCycle (identity A) a}) : twoCycles A := x

theorem second_comp (p q : A.Comparison A (𝟭 C)) :
    second (q.comp p) = second p * second q :=
  congrArg classOf (show (tensoratorEquiv (identity A) (q.comp p) |> asCycle) =
      (tensoratorEquiv (identity A) p |> asCycle) * (tensoratorEquiv (identity A) q |> asCycle)
    from Subtype.ext (tensorDiff_comp p q))

theorem second_identity (A : TensorReassociation C) [A.Coherent] :
    second (identity A) = 1 :=
  congrArg classOf (show (tensoratorEquiv (identity A) (identity A) |> asCycle) = 1
    from Subtype.ext (diff_self _))

end CatLib.Twisting
