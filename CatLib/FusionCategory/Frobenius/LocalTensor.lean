/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:34:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LimitMixed
public import CatLib.FusionCategory.Frobenius.DescendMatrices

/-! # A tensor using finitely many of the word Hom spaces

Index the inputs and outputs by their multiplicities among the colors
in the support. The same global tuple of basis changes acts on every
such tensor, even when the set of colors is infinite.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Filter PlacePermutation Reynolds UltraLimit
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000

variable {k ι I : Type} [Field k] {U : Ultrafilter ι} {w : AbsoluteValue k ℝ≥0}
    {d : I → ℕ}

namespace Reynolds

variable {J : Type} [Fintype J] {D p q : J → ℕ} {L : Type} [Field L]

def blockAction (g : GroupTuple D k) (X : Mixed D p q k) : Mixed D p q k :=
  tensorPower p (matrices g) * X * tensorPower q (matrices g⁻¹)

theorem blockAction_mul (g h : GroupTuple D k) (X : Mixed D p q k) :
    blockAction (g*h) X = blockAction g (blockAction h X) := by
  simp only [blockAction, mul_inv_rev,show ∀ a b : GroupTuple D k,
    matrices (a*b) = matrices a * matrices b from fun _ _ => rfl,tensorPower_mul,Matrix.mul_assoc]

theorem blockAction_map (e : k →+* L) (g : GroupTuple D k) (X : Mixed D p q k) :
    (blockAction g X).map e = blockAction (mapGroup e g) (X.map e) := by
  have hp (r : J → ℕ) (h : GroupTuple D k) :
      (tensorPower r (matrices h)).map e = tensorPower r (matrices (mapGroup e h)) := by
    ext a b
    simp only [Matrix.map_apply,tensorPower, Matrix.of_apply,map_prod]
    rfl
  have hi : mapGroup e g⁻¹ = (mapGroup e g)⁻¹ := by
    funext i
    exact Units.ext (Matrix.ext fun i j => rfl)
  rw [blockAction,blockAction,Matrix.map_mul (f := e),Matrix.map_mul (f := e), hp,hp,hi]

theorem blockAction_limit {g : ι → GroupTuple D k} {G : GroupTuple D (FieldLimit U w)}
    {x : ι → Mixed D p q k} {X : Mixed D p q (FieldLimit U w)}
    (h : BasisLimit U w g G) (hx : MatrixLimit U w x X) :
    MatrixLimit U w (fun n => blockAction (g n) (x n)) (blockAction G X) :=
  ((h.power p).mul hx).mul (h.inv.power q)

end Reynolds

structure LocalTensor (d : I → ℕ) (k : Type) where
  colors : Finset I
  p : colors → ℕ
  q : colors → ℕ
  x : Mixed (d ∘ Subtype.val) p q k

namespace LocalTensor
variable (A : LocalTensor d k)

abbrev Rows := Words (d ∘ Subtype.val) A.p
abbrev Cols := Words (d ∘ Subtype.val) A.q

def block (g : GroupTuple d k) : Matrix A.Rows A.Cols k :=
  let h : GroupTuple (d ∘ (Subtype.val : A.colors → I)) k := fun j => g j.val
  blockAction h A.x

def Integral (w : AbsoluteValue k ℝ≥0) (g : GroupTuple d k) :=
  ∀ i j, w (A.block g i j) ≤ 1

variable {L : Type} [Field L]

def map (e : k →+* L) : LocalTensor d L := ⟨A.colors,A.p,A.q,A.x.map e⟩

theorem block_map (e : k →+* L) (g : GroupTuple d k) (i : A.Rows) (j : A.Cols) :
    e (A.block g i j) = (A.map e).block (mapGroup e g) i j := by
  let h : GroupTuple (d ∘ (Subtype.val : A.colors → I)) k := fun j => g j.val
  exact congrArg (fun m : Mixed (d ∘ Subtype.val) A.p A.q L => m i j) (blockAction_map e h A.x)

theorem block_mul (g h : GroupTuple d k) :
    A.block (g*h) = blockAction (D := d ∘ Subtype.val) (fun j => g j.val) (A.block h) :=
  blockAction_mul (D := d ∘ Subtype.val) (fun j => g j.val) (fun j => h j.val) A.x

theorem transfer {g t : ι → GroupTuple d k} {G T : GroupTuple d (FieldLimit U w)}
    (h : BasisLimit U w (fun n => g n * (t n)⁻¹) G)
    (ht : MatrixLimit U w (fun n => A.block (t n)) ((A.map (incl U w)).block T))
    (hw : IsNonarchimedean w) (he : ∀ᶠ n in U, A.Integral w (g n)) :
    (A.map (incl U w)).Integral (absolute U hw) (G*T) := by
  have hm := blockAction_limit (h.restrict (Subtype.val : A.colors → I)) ht
  have hl : MatrixLimit U w (fun n => A.block (g n)) ((A.map (incl U w)).block (G*T)) := by
    rw [block_mul]
    have eq (n : ι) : A.block (g n) = blockAction (D := d ∘ Subtype.val)
        (fun j => (g n * (t n)⁻¹) j.val) (A.block (t n)) := by
      rw [← block_mul,inv_mul_cancel_right]
    simp_rw [eq]
    exact hm
  exact hl.integral hw (fun i j => he.mono fun n hn => hn i j)

end LocalTensor
end CatLib.Frobenius
