/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:33:57 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.PathCoordinates
public import CatLib.TensorCategory.Recoupling.Pentagon

/-! # Reading associator matrices from a graded tensor product

The tensor bifunctor is fixed. No basis or normalization of the unit constraints
is assumed for the associator. The coefficient of a path is obtained by applying
the actual associator to a left path and evaluating a right path coordinate.
-/

@[expose] public section

universe z
noncomputable section
open CategoryTheory CatLib.FusionChannels

namespace CatLib.FusionMultiplicity.Rules

variable {I k : Type z} [Fintype I] [DecidableEq I] [Field k] (N : Rules I Unit)
local notation "L" => GradedVec.line k

/-- An associator on the tensor bifunctor of `N`, before choosing any unit constraints. -/
structure Associativity (N : Rules I Unit) (k : Type z) [Field k] where
  iso (X Y Z : GradedVec k I) : N.tensor (N.tensor X Y) Z ≅ N.tensor X (N.tensor Y Z)
  naturality {X Y Z X' Y' Z' : GradedVec k I} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    N.tensorHom (N.tensorHom f g) h ≫ (iso X' Y' Z').hom =
      (iso X Y Z).hom ≫ N.tensorHom f (N.tensorHom g h)
  pentagon (W X Y Z : GradedVec k I) :
    N.tensorHom (iso W X Y).hom (𝟙 Z) ≫ (iso W (N.tensor X Y) Z).hom ≫
      N.tensorHom (𝟙 W) (iso X Y Z).hom =
    (iso (N.tensor W X) Y Z).hom ≫ (iso W X (N.tensor Y Z)).hom

/-- A left path `((a ⊗ b → x) ⊗ c → d)` in the triple of simple lines. -/
def leftVector (a b c d x : I) : Fiber (N.tensor (N.tensor (L a) (L b)) (L c)) d :=
  N.pure _ _ x c d () (N.pure _ _ a b x () (lineOne a) (lineOne b)) (lineOne c)

theorem leftVector_ne_zero {a b c d x : I} (hx : N.allows a b x ()) (hd : N.allows x c d ()) :
    N.leftVector (k := k) a b c d x ≠ 0 := by
  intro eq
  have e := congrArg (N.contract x c d (N.contract a b x (lineCoord a) (lineCoord b))
    (lineCoord c)) eq
  simp [leftVector, N.contract_pure hd, N.contract_pure hx] at e

namespace Associativity
variable {N} (D : N.Associativity k)

/-- The coefficient `F(a,b,c;d)[x,y]` in the homogeneous bases, extended by zero. -/
def symbol : CatLib.Recoupling.FSymbol I k := fun a b c d x y =>
  if N.allows b c y () ∧ N.allows a y d () then
    N.rightCoord a b c d y (component (D.iso (L a) (L b) (L c)).hom d (N.leftVector a b c d x))
  else 0

theorem supported {a b c d x y : I} (h : D.symbol a b c d x y ≠ 0) :
    N.allows a b x () ∧ N.allows x c d () ∧ N.allows b c y () ∧ N.allows a y d () := by
  unfold symbol at h
  split at h
  · rename_i hr
    refine ⟨?_, ?_, hr⟩ <;> by_contra hn <;> simp [leftVector, pure, hn] at h
  · contradiction

theorem on_lines (a b c d x : I) :
    component (D.iso (L a) (L b) (L c)).hom d (N.leftVector a b c d x) =
      ∑ y, D.symbol a b c d x y • N.rightVector a b c d y := by
  refine (N.right_expansion _ _ _ _ _).trans ?_
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : N.allows b c y () ∧ N.allows a y d ()
  · rw [symbol, ite_eq_left hy]
  · rw [symbol, ite_eq_right hy]
    rcases not_and_or.mp hy with h | h <;> simp [rightVector, pure, h]

/-- Every admissible left path has a nonzero coefficient, by injectivity
of the associator on homogeneous lines. -/
theorem row {a b c d x : I} (hx : N.allows a b x ()) (hd : N.allows x c d ()) :
    ∃ y, D.symbol a b c d x y ≠ 0 := by
  by_contra! hn
  have z := D.on_lines a b c d x
  simp [hn] at z
  have e := congrArg (fun f => component f d (N.leftVector (k := k) a b c d x))
    (D.iso (L a) (L b) (L c)).hom_inv_id
  simp only [component_comp, z, map_zero, component_id] at e
  exact N.leftVector_ne_zero hx hd e.symm

omit [Fintype I] in
private theorem line_map {a : I} {X : GradedVec k I} (x : Fiber X a) :
    component ((homFromLine a X).symm x) a (lineOne a) = x :=
  (homFromLine a X).apply_symm_apply x

/-- Naturality extends the simple-line formula to arbitrary pure tensors. -/
theorem on_pure (X Y Z : GradedVec k I) (a b c d t : I)
    (x : Fiber X a) (y : Fiber Y b) (z : Fiber Z c) :
    component (D.iso X Y Z).hom d (N.pure _ Z t c d () (N.pure X Y a b t () x y) z) =
      ∑ q, D.symbol a b c d t q • N.pure X _ a q d () x (N.pure Y Z b c q () y z) := by
  have eq := congrArg (fun f => component f d (N.leftVector (k := k) a b c d t))
    (D.naturality ((homFromLine a X).symm x) ((homFromLine b Y).symm y) ((homFromLine c Z).symm z))
  simp only [component_comp, D.on_lines] at eq
  simp only [leftVector, rightVector, map_sum, map_smul,
    tensorHom_pure, line_map] at eq
  exact eq

private theorem four_coord {a b c d e z t : I}
    (hz : N.allows c d z ()) (ht : N.allows b z t ()) (he : N.allows a t e ()) (i j : I) :
    N.contract a t e (lineCoord (k := k) a) (N.rightCoord b c d t z)
      (N.pure _ _ a j e () (lineOne a)
        (N.pure _ _ b i j () (lineOne b) (N.pure _ _ c d i () (lineOne c) (lineOne d)))) =
    if i = z then (if j = t then 1 else 0) else 0 := by
  by_cases hj : j = t
  · subst j
    rw [N.contract_pure he, lineCoord_one, one_mul]
    simp only [ite_true]
    exact N.rightCoord_vector hz ht i
  · rw [N.contract_off hj]
    simp [hj]

/-- The matrix pentagon on any two admissible paths, extracted by evaluating
the categorical pentagon at a fourfold pure tensor and projecting onto
`a ⊗ (b ⊗ (c ⊗ d → z) → t) → e`. -/
theorem symbol_pentagon (a b c d e x p z t : I)
    (hz : N.allows c d z ()) (ht : N.allows b z t ()) (he : N.allows a t e ()) :
    (∑ y, D.symbol a b c p x y * D.symbol a y d e p t * D.symbol b c d t y z) =
      D.symbol x c d e p z * D.symbol a b z e x t := by
  have eq := congrArg (fun f => N.contract a t e (lineCoord (k := k) a) (N.rightCoord b c d t z)
    (component f e (N.pure _ _ p d e () (N.leftVector a b c p x) (lineOne d))))
    (D.pentagon (L a) (L b) (L c) (L d))
  simp only [leftVector, component_comp, tensorHom_pure, component_id, D.on_pure, map_sum,
    map_smul, LinearMap.sum_apply, LinearMap.smul_apply, four_coord hz ht he, smul_eq_mul] at eq
  simp [mul_ite, ← mul_assoc] at eq
  exact eq

end Associativity
end CatLib.FusionMultiplicity.Rules
