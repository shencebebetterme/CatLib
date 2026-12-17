/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:54:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MaskPrefix
public import CatLib.FusionCategory.Frobenius.ColoredBraid

/-! # Retraction of a color stabilizer preserving an initial subset -/

@[expose] public section
namespace CatLib.Frobenius.Disk.Mask
open ArtinBraid ColoredBraid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I : Type*} {n k : ℕ} (h : k ≤ n) (w : Fin n → I)

def colors : Fin k → I := w ∘ Fin.castLE h

theorem index_first {g : GroupOn n} (a : (first h).act g = first h) (i : Fin k) :
    Fin.castLE h (endpointPerm k ((first h).cut g) i) =
      endpointPerm n g (Fin.castLE h i) := by
  have e := cut_index (first h) g (Fin.castLE h i) (by simp [first]) i
    (by rw [first_count]; exact (min_eq_left i.isLt.le).symm)
  rw [a,first_count] at e
  have b := (endpointPerm k ((first h).cut g) i).isLt
  apply Fin.ext
  rw [Fin.val_castLE]
  omega

theorem cut_color {g : GroupOn n} (a : (first h).act g = first h)
    (hg : g ∈ stabilizer w) : (first h).cut g ∈ stabilizer (colors h w) := by
  apply funext
  intro i
  change w (Fin.castLE h (endpointPerm k ((first h).cut g) i)) = w (Fin.castLE h i)
  rw [index_first h a]
  exact congrFun hg _

theorem put_color {g : GroupOn k} (hg : g ∈ stabilizer (colors h w)) :
    put h g ∈ stabilizer w := by
  obtain ⟨a,b,c⟩ := put_laws h g
  apply funext
  intro i
  change w (endpointPerm n (put h g) i) = w i
  rcases lt_or_ge i.val k with hi|hi
  · let j : Fin k := ⟨i,hi⟩
    have e := index_first h a j
    rw [b] at e
    exact (congrArg w e.symm).trans (congrFun hg j)
  rw [c i hi]

def sectionMap : stabilizer (colors h w) →* stabilizer w :=
  ((put h).comp (stabilizer _).subtype).codRestrict _ (fun g => put_color h w g.property)

def Preserved : Prop := ∀ g : stabilizer w, (first h).act g.val = first h

def project (keep : Preserved h w) : stabilizer w →* stabilizer (colors h w) where
  toFun g := ⟨_,cut_color h w (keep g) g.property⟩
  map_one' := Subtype.ext (cut_one (first h))
  map_mul' a b := Subtype.ext ((cut_mul (first h) a.val b.val).trans (by rw [keep b]; rfl))

theorem retract (keep : Preserved h w) (g : stabilizer (colors h w)) :
    project h w keep (sectionMap h w g) = g := Subtype.ext (put_laws h g.val).2.1

end CatLib.Frobenius.Disk.Mask
