/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:14:47 +08:00
-/
module

public import CatLib.TwoCategory.Center.Braiding
public import CatLib.TwoCategory.Gray.Braided.Transparency

/-! # Nondegeneracy on objects of the scalar center

For an abelian label group whose scalar characters separate points,
every coherently transparent object of the center is equivalent to
the tensor unit. Naturality against characters detects the underlying
label. The product axiom for contractions supplies the trivializing
cochain. Neither step follows from testing individual double crossings.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

variable {G K : Type*} [Group G] [AddCommGroup K]
local notation "C" => Z₁ G K
local notation "T" => gray (I := Unit) (G := G) (K := K) (L := Central (MonoidHom.id G))
local notation "Ω" => Central (MonoidHom.id G)
open Gray Gray.Crossing.Cancellation
local notation "β" => braiding (G := G) (K := K)
set_option maxHeartbeats 1000000

private theorem nested_value {A B D E : C} {f : A ⟶ B} {g : B ⟶ A}
    {u : D ⟶ E} {v : E ⟶ D} (e : B = D) (p : f ≫ g ≅ 𝟙 A) (q : u ≫ v ≅ 𝟙 D) :
    (nested e p q).hom.app () = q.hom.app () + p.hom.app () := by
  subst D
  simp only [nested, pre, trans_value, eq_value]
  change 0 + (q.hom.app () + 0) + p.hom.app () = _
  simp

/-- Scalar of the expanded double crossing, including both hexagon cells. -/
theorem split_value {X : C} (k : Contractions (β) X) (Y Z : C) :
    (k.split Y Z).hom.app () = X.cell () () () Y.label.val Z.label.val +
      ((k Z).hom.app () + (k Y).hom.app ()) := by
  unfold Contractions.split Contractions.expanded
  simp only [trans_value, rebase_value, nested_value, eq_value]
  change X.cell () () () Y.label.val Z.label.val + (0 +
    ((0 + ((0 + (k Z).hom.app ()) + (0 + 0 + 0))) +
      (0 + (((k Y).hom.app () + 0) + (0 + 0 + 0))))) = _
  simp

/-- The monodromy contraction changes by evaluation of the gauge at X. -/
theorem transparency_natural {X Y Y' : C} (s : Transparency (β) X) (g : Y ⟶ Y') :
    (s.cell Y').hom.app () = g.cmp () () X.label.val + (s.cell Y).hom.app () := by
  have t := congrArg (fun i => i.hom.app ()) (s.natural g)
  change (s.cell Y').hom.app () + (0 + 0) =
    (0 + (0 + (0 + (g.cmp () () X.label.val + 0)))) + (s.cell Y).hom.app () at t
  simpa using t

theorem transparency_tensor {X : C} (s : Transparency (β) X) (Y Z : C) :
    (s.cell (product Y Z)).hom.app () =
      X.cell () () () Y.label.val Z.label.val + ((s.cell Z).hom.app () + (s.cell Y).hom.app ()) :=
  (congrArg (fun i => i.hom.app ()) (s.tensor Y Z)).trans (split_value s.cell Y Z)

/-- A character is a 1-endomorphism of any central object. -/
def characterGauge (X : C) (χ : Additive G →+ K) : X ⟶ X where
  point := rfl
  cmp _ _ a := χ (Additive.ofMul a)
  unit _ := map_zero χ
  square _ _ _ a b := by
    rw [show Additive.ofMul (a * b) = Additive.ofMul a + Additive.ofMul b from rfl, map_add,
      add_comm]

theorem transparent_label {X : C} (s : Transparency (β) X) (χ : Additive G →+ K) :
    χ (Additive.ofMul X.label.val) = 0 := by
  have t := transparency_natural s (characterGauge X χ)
  exact (add_right_cancel (t.symm.trans (zero_add _).symm) : χ (Additive.ofMul X.label.val) = 0)

/-- A trivialization of the central cocycle determines coherent contractions. -/
def transparentOfGauge {X : C} (f : X ⟶ (T).unit) : Transparency (β) X where
  cell Y := scalarIso (by
    apply Gauge.ext
    funext i j a
    change commutator X Y.label a + commutator Y X.label a = 0
    rw [commutator_invariant f, f.point]
    change 0 - 0 + (Y.cell () () () a 1 - Y.cell () () () 1 a) = 0
    rw [Y.left, Y.right]
    simp) (-f.cmp () () Y.label.val)
  natural {Y Y'} g := by
    apply Iso.ext
    apply Change.ext
    funext i
    change -f.cmp () () Y'.label.val + (0 + 0) =
      (0 + (0 + (0 + (g.cmp () () X.label.val + 0)))) + -f.cmp () () Y.label.val
    rw [g.point, f.point]
    change _ = (0 + (0 + (0 + (g.cmp () () 1 + 0)))) + _
    simp [g.unit]
  tensor Y Z := by
    apply Iso.ext
    apply Change.ext
    funext i
    cases i
    rw [split_value]
    change -f.cmp () () (Y.label.val * Z.label.val) =
      X.cell () () () Y.label.val Z.label.val + (-f.cmp () () Z.label.val + -f.cmp () () Y.label.val)
    have t := f.square () () () Y.label.val Z.label.val
    change _ = _ + (0 : K) at t
    linear_combination (norm := abel) -t

section Abelian
variable {A : Type*} [CommGroup A]

/-- Trivial cocycle with an arbitrary label of an abelian group. -/
def testObject (K : Type*) [AddCommGroup K] (a : A) : Z₁ A K :=
  trivial ⟨a, fun _ => mul_comm _ _⟩

theorem testObject_mul (a b : A) :
    product (testObject K a) (testObject K b) = testObject K (a * b) :=
  Twist.ext (Subtype.ext rfl) (by funext; exact zero_add _)

/-- A system of characters detecting every nonidentity element. -/
def Separates (A K : Type*) [CommGroup A] [AddCommGroup K] : Prop :=
  ∀ a : A, (∀ χ : Additive A →+ K, χ (Additive.ofMul a) = 0) → a = 1

/-- The negative of the contraction defines a gauge to the tensor unit. -/
def gaugeOfTransparent (sep : Separates A K) {X : Z₁ A K}
    (s : Transparency (braiding (G := A) (K := K)) X) : X ⟶ gray.unit where
  point := Subtype.ext (sep X.label.val (transparent_label s))
  cmp _ _ a := -(s.cell (testObject K a)).hom.app ()
  unit _ := by
    have h := transparency_tensor s (testObject K 1) (testObject K 1)
    rw [testObject_mul, one_mul] at h
    change _ = X.cell () () () 1 1 + _ at h
    rw [X.left] at h
    linear_combination (norm := abel) h
  square _ _ _ a b := by
    have h := transparency_tensor s (testObject K a) (testObject K b)
    rw [testObject_mul] at h
    change _ = X.cell () () () a b + _ at h
    change X.cell () () () a b + _ = _ + (0 : K)
    linear_combination (norm := abel) -h

/-- The only coherently transparent objects are equivalent to the tensor unit. -/
theorem transparent_iff_equivalent_unit (sep : Separates A K) (X : Z₁ A K) :
    Nonempty (Transparency (braiding (G := A) (K := K)) X) ↔
      Nonempty (Bicategory.Equivalence X gray.unit) :=
  ⟨fun ⟨s⟩ => ⟨(gaugeOfTransparent sep s).equivalence⟩,
    fun ⟨e⟩ => ⟨transparentOfGauge e.hom⟩⟩

end Abelian
end CatLib.TwoCategory.HigherCenter
