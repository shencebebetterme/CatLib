/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:05:58 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Transport squares for a functor

Object comparisons may differ at the two endpoints. Composition,
inversion and cancellation apply to any functor. Addition and scalar
multiplication only require the corresponding linearity properties.
These squares generalize Ce Shen's transport identities for tensor functors.
-/

@[expose] public section
namespace CatLib.TransportSquare
open CategoryTheory Category

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {X Y Z T : C} {X' Y' Z' T' : D}
    {x : X' ≅ F.obj X} {y : Y' ≅ F.obj Y} {z : Z' ≅ F.obj Z}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}

/-- Given identifications with two functor images, the second map represents
the image of the first. The identifications can vary with both endpoints. -/
def Commutes (x : X' ≅ F.obj X) (y : Y' ≅ F.obj Y) (f : X ⟶ Y) (f' : X' ⟶ Y') : Prop :=
  f' ≫ y.hom = x.hom ≫ F.map f

theorem Commutes.id (x : X' ≅ F.obj X) : Commutes x x (𝟙 _) (𝟙 _) := by
  simp [Commutes]

theorem Commutes.comp (a : Commutes x y f f') (b : Commutes y z g g') :
    Commutes x z (f ≫ g) (f' ≫ g') := by
  unfold Commutes at *
  rw [assoc,b,← assoc,a,assoc,F.map_comp]

theorem Commutes.inverse {i : X ≅ Y} {j : X' ≅ Y'} (a : Commutes x y i.hom j.hom) :
    Commutes y x i.inv j.inv := by
  unfold Commutes at *
  apply (cancel_epi j.hom).mp
  rw [Iso.hom_inv_id_assoc,← assoc,a,assoc,← F.map_comp,Iso.hom_inv_id,F.map_id,comp_id]

theorem Commutes.smul {K : Type*} [Semiring K] [Preadditive C] [Preadditive D]
    [Linear K C] [Linear K D] [F.Linear K] (r : K) (a : Commutes x y f f') :
    Commutes x y (r • f) (r • f') := by
  unfold Commutes at *
  rw [Linear.smul_comp,a,F.map_smul,Linear.comp_smul]

namespace Commutes

variable {a : X' ≅ F.obj X} {b : Y' ≅ F.obj Y} {c : Z' ≅ F.obj Z}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {r : Y ⟶ Z} {s : Y' ⟶ Z'}

theorem congr (h : Commutes a b f g) {f' : X ⟶ Y} {g' : X' ⟶ Y'}
    (e : f' = f) (d : g' = g) : Commutes a b f' g' := e.symm ▸ d.symm ▸ h

theorem pre (h : Commutes a b f g) (k : Commutes a c (f ≫ r) (g ≫ s)) :
    g ≫ s ≫ c.hom = g ≫ b.hom ≫ F.map r := by
  unfold Commutes at *
  rw [← assoc,k,F.map_comp,← assoc g,h,assoc]

theorem pre_comp {d : T' ≅ F.obj T} {m : Z ⟶ T} {n : Z' ⟶ T'}
    (h : Commutes a b f g) (k : Commutes b c r s)
    (t : Commutes a d (f ≫ r ≫ m) (g ≫ s ≫ n)) :
    g ≫ s ≫ n ≫ d.hom = g ≫ s ≫ c.hom ≫ F.map m := by
  simpa only [assoc] using (h.comp k).pre
    (r := m) (s := n) (by simpa only [Commutes,assoc] using t)

theorem cancel [Epi g] (h : Commutes a b f g) (k : Commutes a c (f ≫ r) (g ≫ s)) :
    Commutes b c r s := (cancel_epi g).mp (h.pre k)

variable [Preadditive C] [Preadditive D] [F.Additive]

theorem add {f' : X ⟶ Y} {g' : X' ⟶ Y'} (h : Commutes a b f g) (k : Commutes a b f' g') :
    Commutes a b (f+f') (g+g') := by
  unfold Commutes at *
  rw [Preadditive.add_comp,h,k,F.map_add,Preadditive.comp_add]

end Commutes
end CatLib.TransportSquare
