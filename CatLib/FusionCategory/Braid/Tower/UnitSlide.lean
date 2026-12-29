/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:26:00 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Restriction
public import CatLib.CategoryTheory.Abelian.SimpleComponents
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Detecting the unit slide from endomorphisms of the first three powers

The tensor unit is a chosen summand of `Y`. Sliding that summand from
left to right on two strands intertwines the two copies of `End(Y)`.
Two consecutive slides intertwine the copies of `End(Y ⊗ Y)`.

The corner of a candidate slide is an endomorphism `η` of `Y`. These
two relations express centrality of `η` and `η ⊗ η`. A simple summand
whose square contains every simple forces a normalized corner to be the
identity. The argument needs no braiding or invertibility assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorLink
open CategoryTheory MonoidalCategory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

section Monoidal
variable {C : Type*} [Category* C] [MonoidalCategory C] {Y : C}
    (u : Retract (𝟙_ C) Y)

/-- Insert the chosen copy of the unit to the right of an arbitrary block. -/
def rightInsertAt (X : C) : Retract X (X ⊗ Y) where
  i := (ρ_ X).inv ≫ X ◁ u.i
  r := X ◁ u.r ≫ (ρ_ X).hom
  retract := by rw [assoc, ← whiskerLeft_comp_assoc, u.retract, whiskerLeft_id, id_comp,
    Iso.inv_hom_id]

/-- Right-hand counterpart of `insert` on two strands. -/
abbrev rightInsert := rightInsertAt u Y

theorem rightInsert_proj : (rightInsert u).r ≫ (rightInsert u).i = Y ◁ (u.r ≫ u.i) := by
  simp [rightInsert, rightInsertAt, whiskerLeft_comp]

/-- In a cube, inserting the unit after the first strand is the same
as inserting it before the last strand. -/
theorem rightInsert_tensor :
    (rightInsert u).i ▷ Y = Y ◁ (insert u).i ≫ (α_ Y Y Y).inv := by
  simp only [rightInsert, rightInsertAt, insert, comp_whiskerRight, whiskerLeft_comp, assoc,
    associator_inv_naturality_middle]
  monoidal

/-- Move a unit summand across one strand. -/
def unitSlide : Y ⊗ Y ⟶ Y ⊗ Y := (insert u).r ≫ (rightInsert u).i

@[reassoc] theorem insert_unitSlide : (insert u).i ≫ unitSlide u = (rightInsert u).i := by
  rw [unitSlide, (insert u).retract_assoc]

@[reassoc] theorem unitSlide_rightInsert : unitSlide u ≫ (rightInsert u).r = (insert u).r := by
  rw [unitSlide, assoc, (rightInsert u).retract, comp_id]

/-- The reverse slide is the inverse between the two supported corners. -/
theorem unitSlide_inverse :
    ∃ W : Y ⊗ Y ⟶ Y ⊗ Y, unitSlide u ≫ W = (u.r ≫ u.i) ▷ Y ∧
      W ≫ unitSlide u = Y ◁ (u.r ≫ u.i) := by
  refine ⟨(rightInsert u).r ≫ (insert u).i, ?_, ?_⟩
  · rw [unitSlide_rightInsert_assoc, insert_proj]
  · rw [assoc, insert_unitSlide, rightInsert_proj]

/-- Include an endomorphism of the last two strands into the left-associated cube. -/
def onLastTwo (g : Y ⊗ Y ⟶ Y ⊗ Y) : (Y ⊗ Y) ⊗ Y ⟶ (Y ⊗ Y) ⊗ Y :=
  (α_ Y Y Y).hom ≫ Y ◁ g ≫ (α_ Y Y Y).inv

/-- A criterion expressed entirely in terms of the endomorphism algebras,
their two inclusions and the projection onto the unit summand. -/
structure UnitSlideCriteria (V : Y ⊗ Y ⟶ Y ⊗ Y) : Prop where
  left : (u.r ≫ u.i) ▷ Y ≫ V = V
  right : V ≫ Y ◁ (u.r ≫ u.i) = V
  vacuum : ((u.r ≫ u.i) ▷ Y ≫ Y ◁ (u.r ≫ u.i)) ≫ V =
    (u.r ≫ u.i) ▷ Y ≫ Y ◁ (u.r ≫ u.i)
  single : ∀ f : Y ⟶ Y, Y ◁ f ≫ V = V ≫ f ▷ Y
  double : ∀ g : Y ⊗ Y ⟶ Y ⊗ Y, onLastTwo g ≫ (V ▷ Y ≫ onLastTwo V) =
    (V ▷ Y ≫ onLastTwo V) ≫ g ▷ Y

namespace UnitSlideCriteria

omit [MonoidalCategory C] in
private theorem corner_injective {A B : C} (l r : Retract A B) :
    Function.Injective (fun f : A ⟶ A => l.r ≫ f ≫ r.i) := by
  intro f g h
  have eq := congrArg (fun a => l.i ≫ a ≫ r.r) h
  simpa only [assoc, l.retract_assoc, r.retract, comp_id] using eq

omit [MonoidalCategory C] in
private theorem intertwine_iff {A B : C} (l r : Retract A B) (η f : A ⟶ A) (L R : B ⟶ B)
    (hl : L ≫ l.r = l.r ≫ f) (hr : r.i ≫ R = f ≫ r.i) :
    L ≫ (l.r ≫ η ≫ r.i) = (l.r ≫ η ≫ r.i) ≫ R ↔ f ≫ η = η ≫ f := by
  rw [← (corner_injective l r).eq_iff]
  simp only [assoc, reassoc_of% hl, hr]

theorem insert_r_natural (f : Y ⟶ Y) : Y ◁ f ≫ (insert u).r = (insert u).r ≫ f := by
  simp only [insert, assoc, whisker_exchange_assoc, leftUnitor_naturality]

theorem insert_i_natural (f : Y ⟶ Y) : (insert u).i ≫ Y ◁ f = f ≫ (insert u).i := by
  simp only [insert, assoc, leftUnitor_inv_naturality_assoc, whisker_exchange]

theorem rightInsertAt_i_natural {X : C} (f : X ⟶ X) :
    (rightInsertAt u X).i ≫ f ▷ Y = f ≫ (rightInsertAt u X).i := by
  simp only [rightInsertAt, assoc, rightUnitor_inv_naturality_assoc, whisker_exchange]

theorem insert_unit : u.i ≫ (insert u).i = u.i ≫ (rightInsert u).i := by
  simp only [insert, rightInsert, rightInsertAt, leftUnitor_inv_naturality_assoc,
    rightUnitor_inv_naturality_assoc, unitors_inv_equal, whisker_exchange]

private def withCorner (η : Y ⟶ Y) : Y ⊗ Y ⟶ Y ⊗ Y :=
  (insert u).r ≫ η ≫ (rightInsert u).i

private theorem vacuum_iff (η : Y ⟶ Y) :
    ((u.r ≫ u.i) ▷ Y ≫ Y ◁ (u.r ≫ u.i)) ≫ withCorner u η =
      (u.r ≫ u.i) ▷ Y ≫ Y ◁ (u.r ≫ u.i) ↔ u.i ≫ η = u.i := by
  have p : (u.r ≫ u.i) ▷ Y ≫ Y ◁ (u.r ≫ u.i) =
      (insert u).r ≫ u.r ≫ u.i ≫ (insert u).i := by
    rw [← insert_proj, assoc, insert_i_natural, assoc]
  have a : ((u.r ≫ u.i) ▷ Y ≫ Y ◁ (u.r ≫ u.i)) ≫ withCorner u η =
      (insert u).r ≫ (u.r ≫ u.i ≫ η) ≫ (rightInsert u).i := by
    rw [p]
    simp only [withCorner,assoc,(insert u).retract_assoc]
  have b : (u.r ≫ u.i) ▷ Y ≫ Y ◁ (u.r ≫ u.i) =
      (insert u).r ≫ (u.r ≫ u.i) ≫ (rightInsert u).i := by
    rw [p,insert_unit,assoc u.r]
  rw [a, b, (corner_injective (insert u) (rightInsert u)).eq_iff]
  exact ⟨fun h => by simpa only [u.retract_assoc] using u.i ≫= h, fun h => by rw [h]⟩

private theorem single_iff (η f : Y ⟶ Y) :
    Y ◁ f ≫ withCorner u η = withCorner u η ≫ f ▷ Y ↔ f ≫ η = η ≫ f :=
  intertwine_iff _ _ _ _ _ _ (insert_r_natural u f) (rightInsertAt_i_natural u f)

private theorem middle :
    (rightInsert u).i ▷ Y ≫ (α_ Y Y Y).hom ≫ Y ◁ (insert u).r = 𝟙 _ := by
  rw [rightInsert_tensor, assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, (insert u).retract,
    whiskerLeft_id]

private theorem push_r :
    (push (insert u) Y).r = (α_ Y Y Y).hom ≫ u.r ▷ (Y ⊗ Y) ≫ (λ_ (Y ⊗ Y)).hom := by
  simp only [push, insert, comp_whiskerRight]
  monoidal

theorem push_r_natural (g : Y ⊗ Y ⟶ Y ⊗ Y) :
    onLastTwo g ≫ (push (insert u) Y).r = (push (insert u) Y).r ≫ g := by
  rw [push_r]
  simp only [onLastTwo, assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc, leftUnitor_naturality]

private theorem rightInsertAt_tensor :
    Y ◁ (rightInsert u).i ≫ (α_ Y Y Y).inv = (rightInsertAt u (Y ⊗ Y)).i := by
  simp only [rightInsert, rightInsertAt, whiskerLeft_comp, assoc, associator_inv_naturality_right]
  monoidal

private theorem double_slide (η : Y ⟶ Y) :
    withCorner u η ▷ Y ≫ onLastTwo (withCorner u η) =
      (push (insert u) Y).r ≫ (η ⊗ₘ η) ≫ (rightInsertAt u (Y ⊗ Y)).i := by
  simp only [withCorner, onLastTwo, comp_whiskerRight, whiskerLeft_comp, assoc, push,
    MonoidalCategory.tensorHom_def]
  rw [reassoc_of% middle u, rightInsertAt_tensor]

private theorem double_iff (η : Y ⟶ Y) (g : Y ⊗ Y ⟶ Y ⊗ Y) :
    onLastTwo g ≫ (withCorner u η ▷ Y ≫ onLastTwo (withCorner u η)) =
      (withCorner u η ▷ Y ≫ onLastTwo (withCorner u η)) ≫ g ▷ Y ↔
      g ≫ (η ⊗ₘ η) = (η ⊗ₘ η) ≫ g := by
  rw [double_slide]
  exact intertwine_iff _ _ _ _ _ _ (push_r_natural u g) (rightInsertAt_i_natural u g)


/-- The two relations on the algebras are centrality of the corner
and of its tensor square. The vacuum normalization fixes the unit line. -/
theorem factors {u : Retract (𝟙_ C) Y} {V : Y ⊗ Y ⟶ Y ⊗ Y} (h : UnitSlideCriteria u V) :
    ∃ η : Y ⟶ Y, V = (insert u).r ≫ η ≫ (rightInsert u).i ∧
      u.i ≫ η = u.i ∧ (∀ f : Y ⟶ Y, f ≫ η = η ≫ f) ∧
      ∀ g : Y ⊗ Y ⟶ Y ⊗ Y, g ≫ (η ⊗ₘ η) = (η ⊗ₘ η) ≫ g := by
  let η := (insert u).i ≫ V ≫ (rightInsert u).r
  have e : V = withCorner u η := by
    unfold withCorner η
    rw [assoc (insert u).i, assoc V, ← assoc (insert u).r, insert_proj,
      rightInsert_proj, h.right, h.left]
  have a := h.vacuum
  have b := h.single
  have c := h.double
  rw [e] at a b c
  exact ⟨η, e, (vacuum_iff u η).mp a, fun f => (single_iff u η f).mp (b f),
    fun g => (double_iff u η g).mp (c g)⟩

end UnitSlideCriteria

open UnitSlideCriteria in
/-- The standard, unbraided unit slide satisfies the algebraic criterion. -/
theorem unitSlide_criteria : UnitSlideCriteria u (unitSlide u) := by
  have e : unitSlide u = withCorner u (𝟙 Y) := by rw [withCorner, id_comp, unitSlide]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← insert_proj, assoc, insert_unitSlide, unitSlide]
  · rw [← rightInsert_proj, unitSlide_rightInsert_assoc, unitSlide]
  · rw [e]
    exact (vacuum_iff _ _).mpr (comp_id _)
  · intro f
    rw [e]
    exact (single_iff _ _ _).mpr (by rw [comp_id, id_comp])
  · intro g
    rw [e]
    exact (double_iff _ _ _).mpr (by rw [id_tensorHom_id, comp_id, id_comp])

end Monoidal

namespace UnitSlideCriteria
section Fusion
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] {S Y : C} [Simple S] (s : Retract S Y)
    (u : Retract (𝟙_ C) Y) (η : Y ⟶ Y)
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Restricting a central endomorphism to a simple summand gives a scalar.
Its tensor square has the squared scalar on the entire square of the summand. -/
private theorem scalar_on_square (central : ∀ f : Y ⟶ Y, f ≫ η = η ≫ f) :
    ∃ a : k, (s.i ⊗ₘ s.i) ≫ (η ⊗ₘ η) = a • (s.i ⊗ₘ s.i) := by
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id k (s.i ≫ η ≫ s.r)
  have e : s.i ≫ η = c • s.i := by
    calc
      _ = (s.i ≫ η ≫ s.r) ≫ s.i := by
        rw [assoc, assoc, ← central (s.r ≫ s.i), assoc s.r, s.retract_assoc]
      _ = _ := by rw [← hc, Linear.smul_comp, id_comp]
  refine ⟨c * c, ?_⟩
  rw [tensorHom_comp_tensorHom, e]
  simp [MonoidalCategory.tensorHom_def, Linear.smul_comp, Linear.comp_smul, smul_smul]

include s in
/-- If the square of the summand covers all simples, centrality on the
second power propagates its scalar to every map into the first power. -/
theorem normalized_eq_id (cover : Covers (S ⊗ S)) (fixed : u.i ≫ η = u.i)
    (central : ∀ f : Y ⟶ Y, f ≫ η = η ≫ f)
    (square : ∀ g : Y ⊗ Y ⟶ Y ⊗ Y, g ≫ (η ⊗ₘ η) = (η ⊗ₘ η) ≫ g) :
    η = 𝟙 Y := by
  obtain ⟨a,ha⟩ := scalar_on_square k s η central
  have p : (s.i ⊗ₘ s.i) ≫ (s.r ⊗ₘ s.r) = 𝟙 _ := by
    rw [tensorHom_comp_tensorHom, s.retract, id_tensorHom_id]
  have j : (insert u).i ≫ (η ⊗ₘ η) = η ≫ (insert u).i := by
    simp only [insert, MonoidalCategory.tensorHom_def, assoc, ← comp_whiskerRight_assoc, fixed,
      leftUnitor_inv_naturality_assoc, whisker_exchange]
  have on_maps (f : S ⊗ S ⟶ Y) : f ≫ η = a • f := by
    have h := ((s.i ⊗ₘ s.i) ≫= square ((s.r ⊗ₘ s.r) ≫ f ≫ (insert u).i)) =≫ (insert u).r
    simpa only [assoc, reassoc_of% p, reassoc_of% ha, reassoc_of% j, Linear.smul_comp,
      id_comp, (insert u).retract, comp_id] using h
  have e : η = a • 𝟙 Y := by
    apply FusionCenter.hom_ext_from_simple k
    intro i f
    obtain ⟨t⟩ := cover i
    simpa only [assoc, t.retract_assoc, Linear.comp_smul, comp_id] using t.i ≫= on_maps (t.r ≫ f)
  have nz : u.i ≠ 0 := by
    let := FusionCategory.simpleUnit (C := C) k
    intro h
    exact id_nonzero (𝟙_ C) (by rw [← u.retract, h, zero_comp])
  have one : a = 1 := smul_left_injective k nz (by
    simpa only [e, Linear.comp_smul, comp_id, one_smul] using fixed)
  rw [e, one, one_smul]

include s in
/-- The solution of the endomorphism relations is unique. -/
theorem unique {u : Retract (𝟙_ C) Y} {V : Y ⊗ Y ⟶ Y ⊗ Y} (h : UnitSlideCriteria u V)
    (cover : Covers (S ⊗ S)) : V = unitSlide u := by
  obtain ⟨a,e,f,c,d⟩ := h.factors
  rw [e, normalized_eq_id k s u a cover f c d, id_comp, unitSlide]

end Fusion
end UnitSlideCriteria

end CatLib.TensorLink
