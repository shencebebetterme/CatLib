/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:15:31 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardFourfold

/-!
# The pentagon defect of a Brauer–Picard diagram

The short path is the defect times the long path, so the defect is
the inverse of the scalar of the loop. Changing the tetrahedra by
scalars multiplies the defect by the inverse of their coboundary.

Adapted from quantum-topology R1248 (4934c65), copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.BrauerPicard.PreSimplex
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4200
universe u
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {ι : Type} [Preorder ι] (x : PreSimplex k C ι)
    {i j l m n o : ι} {p : i ≤ j} {q : j ≤ l} {r : l ≤ m} {s : m ≤ n} {t : n ≤ o}

local infixr:70 " ⋆ " => x.mul
local infixr:81 " ◁ " => x.left
local infixl:81 " ▷ " => x.right

/-- All fourfold products have the same pentagon ratio. -/
def PentagonAt (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n) (z : kˣ) : Prop :=
  ∀ (a : x.Obj p) (b : x.Obj q) (c : x.Obj r) (d : x.Obj s),
    x.shortPath a b c d = z • x.longPath a b c d

theorem existsUnique_pentagonAt (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n) :
    ∃! z, x.PentagonAt p q r s z := by
  obtain ⟨z,h⟩ := x.loop_scalar p q r s
  have hz : x.PentagonAt p q r s z⁻¹ := by
    intro a b c d
    rw [h,inv_smul_smul]
  refine ⟨_,hz,fun w hw => ?_⟩
  obtain ⟨a,b,c,d,ha⟩ := x.exists_nonzero_four p q r s
  exact Units.ext (smul_left_injective k (x.hom_ne_zero_of_iso ha (x.longPath a b c d))
    ((hw a b c d).symm.trans (hz a b c d)))

open Classical in
/-- The scalar on a five-vertex chain, extended by one off the ordered tuples. -/
def defect (i j l m n : ι) : kˣ :=
  if h : ∃ (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n) (z : kˣ), x.PentagonAt p q r s z then
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose else 1

theorem pentagonAt_defect (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n) :
    x.PentagonAt p q r s (x.defect i j l m n) := by
  obtain ⟨z, hz, -⟩ := x.existsUnique_pentagonAt p q r s
  have h : ∃ (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n) (z : kˣ),
      x.PentagonAt p q r s z := ⟨p, q, r, s, z, hz⟩
  rw [defect, dite_eq_left h]
  exact h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

theorem defect_eq {z : kˣ} (h : x.PentagonAt p q r s z) : x.defect i j l m n = z :=
  (x.existsUnique_pentagonAt p q r s).unique (x.pentagonAt_defect p q r s) h

theorem pentagon (a : x.Obj p) (b : x.Obj q) (c : x.Obj r) (d : x.Obj s) :
    x.α (a ⋆ b) c d ≫ x.α a b (c ⋆ d) =
      x.defect i j l m n • (x.α a b c ▷ d ≫ x.α a (b ⋆ c) d ≫ a ◁ x.α b c d) :=
  x.pentagonAt_defect p q r s a b c d

/-- Scale each tetrahedron while retaining the edges and triangles. -/
def rescale (β : ι → ι → ι → ι → kˣ) : PreSimplex k C ι where
  edge := x.edge
  triangle := x.triangle
  tetrahedron {i j l m} p q r := β i j l m • x.tetrahedron p q r

theorem defect_rescale (β : ι → ι → ι → ι → kˣ) (p : i ≤ j) (q : j ≤ l)
    (r : l ≤ m) (s : m ≤ n) :
    (x.rescale β).defect i j l m n = x.defect i j l m n *
      (β i l m n * β i j l n / (β j l m n * β i j m n * β i j l m)) := by
  refine (x.rescale β).defect_eq (p := p) (q := q) (r := r) (s := s) fun a b c d => ?_
  change (β i l m n • x.α (a ⋆ b) c d) ≫ (β i j l n • x.α a b (c ⋆ d)) =
    (x.defect i j l m n * (β i l m n * β i j l n / (β j l m n * β i j m n * β i j l m))) •
      ((β i j l m • x.α a b c) ▷ d ≫ (β i j m n • x.α a (b ⋆ c) d) ≫
        a ◁ (β j l m n • x.α b c d))
  simp only [x.map_smul_right, x.map_smul_left, Linear.units_smul_comp, Linear.comp_units_smul,
    smul_smul, x.pentagon]
  congr 1
  rw [mul_assoc (x.defect i j l m n), div_mul_cancel]
  ac_rfl

/-- Comparing the two paths through the six pentagons of the
fivefold product yields the multiplicative four-cocycle identity. -/
theorem defect_cocycle (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n) (t : n ≤ o) :
    x.defect i l m n o * x.defect i j l n o * x.defect i j l m n =
      x.defect j l m n o * x.defect i j m n o * x.defect i j l m o := by
  obtain ⟨A,B,Y,D,h⟩ := x.exists_nonzero_four p q r s
  obtain ⟨E,hE⟩ := (x.edge _ _ t).property.exists_nonzero
  let R := (x.α A B Y ▷ D) ▷ E ≫ x.α A (B ⋆ Y) D ▷ E ≫ x.α A ((B ⋆ Y) ⋆ D) E ≫
    A ◁ (x.α B Y D ▷ E) ≫ A ◁ x.α B (Y ⋆ D) E ≫ A ◁ B ◁ x.α Y D E
  let top := x.α ((A ⋆ B) ⋆ Y) D E ≫ x.α (A ⋆ B) Y (D ⋆ E) ≫ x.α A B (Y ⋆ D ⋆ E)
  have h₁ : top = (x.defect i l m n o * x.defect i j l n o * x.defect i j l m n) • R := by
    have hD := congrArg (fun f => f ▷ E) (x.pentagon A B Y D)
    simp only [x.right_comp,x.map_smul_right] at hD
    unfold top
    rw [reassoc_of% (x.pentagon (A ⋆ B) Y D E)]
    simp only [Linear.units_smul_comp, Category.assoc]
    rw [x.naturality_last, reassoc_of% (x.pentagon A B (Y ⋆ D) E)]
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc, smul_smul]
    rw [reassoc_of% hD]
    simp only [Linear.units_smul_comp, Category.assoc, smul_smul, x.naturality_middle_assoc,
      R, mul_assoc]
  have h₂ : top = (x.defect j l m n o * x.defect i j m n o * x.defect i j l m o) • R := by
    have hA := congrArg (fun g => A ◁ g) (x.pentagon B Y D E)
    simp only [x.left_comp,x.map_smul_left] at hA
    unfold top
    rw [x.pentagon A B Y (D ⋆ E), Linear.comp_units_smul, ← x.naturality_first_assoc,
      reassoc_of% (x.pentagon A (B ⋆ Y) D E)]
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc, smul_smul]
    rw [hA]
    simp only [Linear.comp_units_smul, smul_smul, R]
    congr 1
    ac_rfl
  have : IsIso R := by unfold R; infer_instance
  exact Units.ext (smul_left_injective k (x.hom_ne_zero_of_iso (x.nonzero h hE) R)
    (h₁.symm.trans h₂))

end CatLib.BrauerPicard.PreSimplex
