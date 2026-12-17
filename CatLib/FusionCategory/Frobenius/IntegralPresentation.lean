/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:10:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SourceBasis

/-!
# Source frames from a norm and integral word presentations

In §6 of Hexagon 2612.01644v2 one chooses the simple-column bases before
passing to the target. The comparison maps for word presentations need
only preserve the source unit ball. Neither their coefficients nor the
frames of an arbitrary word are independent inputs.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Functor.LaxMonoidal FusionCenter Module
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {D C : Type*} [Category* D] [Category* C]
    [FusionCategory k D] [FusionCategory k C] {Word : C → Prop}

/-- The part of a source norm used to construct the simple frames.
The duality defect is uniform over objects of the source. -/
structure SourceNorm (p : PivotalStructure D) (v : AbsoluteValue k ℝ≥0) where
  r : ∀ ⦃X Y : D⦄, (X ⟶ Y) → ℝ≥0
  scalar : ∀ {X Y : D} (a : k) (f : X ⟶ Y), r (a • f) = v a * r f
  id_le : ∀ X, r (𝟙 X) ≤ 1
  comp_le : ∀ {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z), r (f ≫ g) ≤ r f * r g
  tensor_le : ∀ {X Y U V : D} (f : X ⟶ Y) (g : U ⟶ V), r (f ⊗ₘ g) ≤ r f * r g
  K : ℝ≥0
  one_le : 1 ≤ K
  test : ∀ {X Y : D} (f : X ⟶ Y), f ≠ 0 →
    ∃ g : Y ⟶ X, 0 < r g ∧ r f * r g ≤ K * v (comparisonTrace k p.iso X (f ≫ g))
  orth : ∀ (X : D) (i : SimpleClass D), ∃ n, ∃ a : Basis (Fin n) k (i.rep ⟶ X),
    ∀ f, r f = Finset.univ.sup fun j => v (a.repr f j)

/-- Present a target word by an object of the source. The comparison for
a product lifts in both directions, and each distinguished map lifts
between the chosen presentations with size at most one. -/
structure IntegralPresentation (F : D ⥤ C) [F.Monoidal] (s : WordMoves Word)
    (r : ∀ ⦃X Y : D⦄, (X ⟶ Y) → ℝ≥0) where
  src : ∀ ⦃A⦄, Word A → D
  iso : ∀ ⦃A⦄ (ha : Word A), F.obj (src ha) ≅ A
  join : ∀ ⦃A B⦄ (ha : Word A) (hb : Word B), src (s.tensor ha hb) ≅ src ha ⊗ src hb
  join_hom : ∀ ⦃A B⦄ (ha : Word A) (hb : Word B), r (join ha hb).hom ≤ 1
  join_inv : ∀ ⦃A B⦄ (ha : Word A) (hb : Word B), r (join ha hb).inv ≤ 1
  map_join : ∀ ⦃A B⦄ (ha : Word A) (hb : Word B),
    F.map (join ha hb).hom = (iso (s.tensor ha hb)).hom ≫
      ((iso ha).inv ⊗ₘ (iso hb).inv) ≫ μ F (src ha) (src hb)
  lift : ∀ ⦃A B⦄ (ha : Word A) (hb : Word B) (f : A ⟶ B), s.good f →
    ∃ g : src ha ⟶ src hb, r g ≤ 1 ∧ F.map g = (iso ha).hom ≫ f ≫ (iso hb).inv

namespace SourceNorm
variable {p : PivotalStructure D} {v : AbsoluteValue k ℝ≥0} (n : SourceNorm p v)

/-- A nonzero simple column has a nonzero coordinate. -/
theorem column_pos {X : D} {i : SimpleClass D} (f : i.rep ⟶ X) (hf : f ≠ 0) :
    0 < n.r f := by
  obtain ⟨m, a, ha⟩ := n.orth X i
  exact CoordinateExtension.norm_pos v (fun x => n.r x) a ha f hf

/-- The identity is an idempotent of positive size on every simple.
Cancellation gives the lower bound without an extra normalization axiom. -/
theorem simple_id (i : SimpleClass D) : n.r (𝟙 i.rep) = 1 := by
  have hp := n.column_pos (i := i) (𝟙 i.rep) (id_nonzero i.rep)
  have h := n.comp_le (𝟙 i.rep) (𝟙 i.rep)
  rw [Category.id_comp] at h
  exact le_antisymm (n.id_le _) (le_of_mul_le_mul_right (by rw [one_mul]; exact h) hp)

theorem scalar_id (i : SimpleClass D) (a : k) : n.r (a • 𝟙 i.rep) = v a := by
  rw [n.scalar, n.simple_id, mul_one]

variable [IsAlgClosed k] [Fintype (SimpleClass D)] {F : D ⥤ C} [F.Monoidal]
    {s : WordMoves Word} (a : IntegralPresentation F s n.r) (hv : IsNonarchimedean v)

/-- Use orthonormal simple columns and their composition-dual rows. The
row bound is exactly the given trace defect, with no extra factor for
the length or the multiplicities of a word. -/
def frames : SourceFrames F SimpleClass.rep s v :=
  let b := BlockFrame.exists_bounded p v n.r n.K n.test hv n.orth
  { simple := fun _ => inferInstance
    distinct := fun i j e => by
      simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨e⟩
    r := n.r
    scalar_id := n.scalar_id
    comp_le := n.comp_le
    tensor_le := n.tensor_le
    frame := b.choose
    K := n.K
    one_le := n.one_le
    col := b.choose_spec.1
    row := b.choose_spec.2
    src := a.src
    iso := a.iso
    join := a.join
    join_hom := a.join_hom
    join_inv := a.join_inv
    map_join := a.map_join
    lift := a.lift }

end SourceNorm
end CatLib.Frobenius
