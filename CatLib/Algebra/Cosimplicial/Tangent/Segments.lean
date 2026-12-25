/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:53:21 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.Complex


/-! # Consecutive intervals and the cofaces of a cup product

The last face on the left and the first face on the right describe
the same pair of separated intervals.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {m n k a b c : ℕ}

/-- The vertices of a subinterval starting at p. -/
def segment (p : ℕ) (e : p+m ≤ k) : ⦋m⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.Hom.mk ⟨fun i : Fin (m+1) => ⟨p+i.val, show p+i.val < k+1 by omega⟩, fun _ _ h => Nat.add_le_add_left h p⟩

@[simp] theorem segment_val (p : ℕ) (e : p+m ≤ k) (i : Fin (m+1)) :
    ((segment p e).toOrderHom i).val = p+i.val := rfl

theorem segment_zero (e : 0+m ≤ m) : segment 0 e = 𝟙 ⦋m⦌ := by
  apply SimplexCategory.Hom.ext
  ext i
  exact Nat.zero_add _

theorem segment_comp (p q : ℕ) (e : p+m ≤ n) (d : q+n ≤ k) :
    segment p e ≫ segment q d = segment (q+p) (show q+p+m ≤ k by omega) := by
  apply SimplexCategory.Hom.ext
  ext i
  exact (Nat.add_assoc q p i.val).symm

/-- The left block includes the common vertex. -/
abbrev front (e : m+n=k) := segment 0 (show 0+m ≤ k by omega)

/-- The right block starts at the common vertex. -/
abbrev back (e : m+n=k) := segment m e.le

theorem face_val (j : Fin (k+2)) (i : Fin (k+1)) :
    ((δ j).toOrderHom i).val = if i.val < j.val then i.val else i.val+1 := by
  change (j.succAbove i).val = _
  split
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by assumption), Fin.val_castSucc]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by exact le_of_not_gt (by assumption)), Fin.val_succ]

def early (e : m+n=k) (i : Fin (m+1)) : Fin (k+2) := ⟨i.val, by omega⟩

def late (e : m+n=k) (j : Fin (n+1)) : Fin (k+2) := ⟨m+j.succ.val, by omega⟩

theorem front_early (e : m+n=k) (l : (m+1)+n=k+1) (i : Fin (m+1)) :
    front e ≫ δ (early e i) = δ i.castSucc ≫ front l := by
  apply SimplexCategory.Hom.ext
  ext j
  simp [front, comp_toOrderHom, face_val, early]

theorem back_early (e : m+n=k) (l : (m+1)+n=k+1) (i : Fin (m+1)) :
    back e ≫ δ (early e i) = back l := by
  apply SimplexCategory.Hom.ext
  ext j
  simp only [back, comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    face_val, segment_val, early]
  split <;> omega

theorem front_late (e : m+n=k) (r : m+(n+1)=k+1) (i : Fin (n+1)) :
    front e ≫ δ (late e i) = front r := by
  apply SimplexCategory.Hom.ext
  ext j
  simp only [front, comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    face_val, segment_val, late, Fin.val_succ]
  have hj : j.val < m+1 := j.isLt
  split <;> omega

theorem back_late (e : m+n=k) (r : m+(n+1)=k+1) (i : Fin (n+1)) :
    back e ≫ δ (late e i) = δ i.succ ≫ back r := by
  apply SimplexCategory.Hom.ext
  ext j
  simp [back, comp_toOrderHom, face_val, late]
  split <;> omega

theorem front_last (l : (m+1)+n=k+1) (r : m+(n+1)=k+1) :
    δ (Fin.last (m+1)) ≫ front l = front r := by
  apply SimplexCategory.Hom.ext
  ext j
  simp [front, comp_toOrderHom, face_val]
  exact Nat.le_of_lt_succ j.isLt

theorem back_zero (l : (m+1)+n=k+1) (r : m+(n+1)=k+1) :
    δ 0 ≫ back r = back l := by
  apply SimplexCategory.Hom.ext
  ext j
  simp [back, comp_toOrderHom, face_val]
  omega

end CatLib.Cosimplicial.Tangent
