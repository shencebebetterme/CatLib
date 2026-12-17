/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:42:42 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Pentagon.Tensor
public import CatLib.TwoCategory.Pointed.Pentagon.Normalization

/-! # Pentagon modifications and the five-object coherence law

The two sides of the associahedron each paste three pentagonal faces.
The remaining faces commute strictly in this skeleton. In particular,
the outer two faces are tensored with identity 2-cells, and all six
faces are whiskered to common endpoints before composing them.
Compare Décoppet and Yu, *Fiber 2-Functors and Tambara-Yamagami Fusion
2-Categories*, p. 9, https://arxiv.org/abs/2306.08117.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.Pentagon
open CategoryTheory
open scoped Bicategory CategoryTheory.Prod Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false

universe u v
variable {G : Type u} {A : Type v} [Group G] [CommGroup A]

local notation "V" => Vertex G A

/-- The invertible modification from the two-step to the three-step
reassociation has prescribed components `π a b c d`. -/
def pentagonator (π : G → G → G → G → A) : short G A ≅ long G A :=
  modification (fun x : Quad G A =>
    π x.1.1.1.degree x.1.1.2.degree x.1.2.degree x.2.degree)
    fun f => Prod.ext (Prod.ext (Prod.ext (Vertex.ext f.1.1.1.eq)
      (Vertex.ext f.1.1.2.eq)) (Vertex.ext f.1.2.eq)) (Vertex.ext f.2.eq)

/-- Whisker a face along the unique paths at its left and right endpoints. -/
def frame {x y z t : V} {f g : z ⟶ t} (r : x ⟶ y) (η : f ⟶ g)
    (p : x.degree = z.degree) (q : t.degree = y.degree) : r ⟶ r :=
  (⟨p⟩ : x ⟶ z) ◁ η ▷ (⟨q⟩ : t ⟶ y)

/-- Tensor two scalar 2-cells by the tensor pseudofunctor. -/
def pairCell {x x' y y' : V} {f f' : x ⟶ x'} {g g' : y ⟶ y'}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (gray G A).map f g ⟶ (gray G A).map f' g' :=
  (tensor G A).map₂ (a := (x,y)) (b := (x',y')) (f := (f,g)) (g := (f',g')) (η ×ₘ θ)

/-- The reassociation arrow from the left comb to the right comb. -/
def route (A : Type v) (a b c d e : G) :
    Arrow (⟨a*b*c*d*e⟩ : Vertex G A) ⟨a*(b*(c*(d*e)))⟩ :=
  ⟨by simp only [mul_assoc]⟩

variable (P : short G A ≅ long G A)

/-- The 2-cell on a single homogeneous quadruple. -/
abbrev face (a b c d : G) :=
  P.hom.as.app (((⟨a⟩,⟨b⟩),⟨c⟩),⟨d⟩)

/-- Read the scalar of each component of an invertible modification. -/
def coefficient (a b c d : G) : A := face P a b c d

@[simp] theorem coefficient_pentagonator (π : G → G → G → G → A) :
    coefficient (pentagonator π) = π := rfl

@[simp] theorem pentagonator_coefficient : pentagonator (coefficient P) = P := by
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro x
  rfl

/-- Paste the faces with signs `+` in the inhomogeneous bar differential. -/
def positive (a b c d e : G) : route A a b c d e ⟶ route A a b c d e :=
  let r := route A a b c d e
  (frame r (pairCell (𝟙 (𝟙 (⟨a⟩ : V))) (face P b c d e))
    (show a*b*c*d*e = a*(b*c*d*e) by simp only [mul_assoc]) rfl ≫
    frame r (face P a (b*c) d e)
      (show a*b*c*d*e = a*(b*c)*d*e by simp only [mul_assoc])
      (show a*((b*c)*(d*e)) = a*(b*(c*(d*e))) by simp only [mul_assoc])) ≫
    frame r (face P a b c (d*e))
      (show a*b*c*d*e = a*b*c*(d*e) by simp only [mul_assoc]) rfl

/-- Paste the three complementary faces. -/
def negative (a b c d e : G) : route A a b c d e ⟶ route A a b c d e :=
  let r := route A a b c d e
  (frame r (face P (a*b) c d e) rfl
    (show a*b*(c*(d*e)) = a*(b*(c*(d*e))) by simp only [mul_assoc]) ≫
    frame r (face P a b (c*d) e)
      (show a*b*c*d*e = a*b*(c*d)*e by simp only [mul_assoc])
      (show a*(b*(c*d*e)) = a*(b*(c*(d*e))) by simp only [mul_assoc])) ≫
    frame r (pairCell (face P a b c d) (𝟙 (𝟙 (⟨e⟩ : V)))) rfl
      (show a*(b*(c*d))*e = a*(b*(c*(d*e))) by simp only [mul_assoc])

/-- Five-object coherence is equality of two pastings of 2-cells. -/
def Coherent : Prop := ∀ a b c d e, positive P a b c d e = negative P a b c d e

/-- Trivial unit modifications require that a face on any degenerate
quadruple be the identity 2-cell. -/
structure Unital : Prop where
  left (a b c : G) : face P 1 a b c = 𝟙 ((short G A).app (((⟨1⟩,⟨a⟩),⟨b⟩),⟨c⟩))
  second (a b c : G) : face P a 1 b c = 𝟙 ((short G A).app (((⟨a⟩,⟨1⟩),⟨b⟩),⟨c⟩))
  third (a b c : G) : face P a b 1 c = 𝟙 ((short G A).app (((⟨a⟩,⟨b⟩),⟨1⟩),⟨c⟩))
  right (a b c : G) : face P a b c 1 = 𝟙 ((short G A).app (((⟨a⟩,⟨b⟩),⟨c⟩),⟨1⟩))

/-- Evaluating the pasted cells gives precisely the multiplicative four-cocycle law. -/
theorem coherent_iff : Coherent P ↔ IsFourCocycle (coefficient P) := by
  unfold Coherent IsFourCocycle
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c =>
    forall_congr' fun d => forall_congr' fun e => ?_
  let π := coefficient P
  change ((1 * π b c d e) * π a (b*c) d e * π a b c (d*e) =
    π (a*b) c d e * π a b (c*d) e * (π a b c d * 1)) ↔ _
  rw [one_mul, mul_one]

/-- Evaluating the unit constraints gives normalization. -/
theorem unital_iff : Unital P ↔ Normalized (coefficient P) :=
  ⟨fun n => ⟨n.left,n.second,n.third,n.right⟩,
    fun n => ⟨n.one_left,n.one_second,n.one_third,n.one_right⟩⟩

/-- Strict unit and tensor data equipped with a coherent pentagon modification. -/
@[ext] structure Model (G : Type u) (A : Type v) [Group G] [CommGroup A] where
  pentagon : short G A ≅ long G A
  coherent : Coherent pentagon
  unital : Unital pentagon

namespace Model

/-- Twist the identity pentagon by a normalized four-cocycle. -/
def twist {π : G → G → G → G → A} (h : IsFourCocycle π) (n : Normalized π) : Model G A :=
  ⟨pentagonator π, (coherent_iff _).mpr h, (unital_iff _).mpr n⟩

/-- The trivial twist has identity modification on every quadruple. -/
def trivial (G A : Type*) [Group G] [CommGroup A] : Model G A :=
  twist trivial_four normalized_one

variable (M : Model G A)

/-- Extract the raw scalar four-cochain. -/
def scalar := coefficient M.pentagon

theorem cocycle : IsFourCocycle M.scalar := (coherent_iff _).mp M.coherent

theorem normalized : Normalized M.scalar := (unital_iff _).mp M.unital

@[simp] theorem twist_scalar : twist M.cocycle M.normalized = M :=
  Model.ext (pentagonator_coefficient _)

end Model

end CatLib.TwoCategory.Pointed.Pentagon
