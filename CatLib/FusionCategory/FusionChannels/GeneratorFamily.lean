/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:16:51 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorLinkPowers
public import CatLib.CategoryTheory.Semisimple.SchurComparison

/-! # Fullness of tensor links on a family of simple generators

A link is spanned by a family if every map into it from a member of
the family lifts. Identity decompositions turn this into a finite test.
The tensor lemma reduces products to words beginning with a generator.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorLink
open CategoryTheory MonoidalCategory Category MonoidalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {V : I → C} {W : I → D} {X Y Z R : C} {X' Y' Z' R' : D}

def Spanned (L : ∀ i, TensorLink F (V i) (W i)) (P : TensorLink F X X') : Prop :=
  ∀ i, (L i).FullPair P

namespace Spanned
variable {L : ∀ i, TensorLink F (V i) (W i)}
    {P : TensorLink F X X'} {Q : TensorLink F Y Y'} {S : TensorLink F Z Z'}
    {T : TensorLink F R R'}

theorem iso (h : Spanned L P) {e : X ≅ Y} {e' : X' ≅ Y'} (p : P.Pairs Q e.hom e'.hom) :
    Spanned L Q := by
  intro i f
  simpa only [assoc,Iso.inv_hom_id,comp_id] using
    (h i (f ≫ e.inv)).comp (show P.Lifts Q e.hom from ⟨_,p⟩)

theorem of_iso (h : Spanned L Q) {e : X ≅ Y} {e' : X' ≅ Y'}
    (p : P.Pairs Q e.hom e'.hom) : Spanned L P := h.iso (e := e.symm) (e' := e'.symm) p.inv

variable [Preadditive C] [Preadditive D] [MonoidalPreadditive C] [MonoidalPreadditive D]
  [F.Additive]

/-- Descend through any finite direct sum. The indices need not label
distinct objects, so the same lemma applies to higher multiplicities. -/
theorem of_splitting {J : Type*} [Fintype J] {A : J → C} {B : J → D}
    (a : ∀ j, TensorLink F (A j) (B j))
    (h : ∀ j, Spanned L (a j)) {i : ∀ j, A j ⟶ X} {r : ∀ j, X ⟶ A j}
    (p : ∀ j, (a j).Lifts P (i j)) (total : ∑ j, r j ≫ i j = 𝟙 _) :
    Spanned L P := by
  intro n f
  have t : ∑ j, (f ≫ r j) ≫ i j = f := by
    simp only [assoc,← Preadditive.comp_sum,total,comp_id]
  rw [← t]
  exact lift_sum _ _ (fun j => (h j n (f ≫ r j)).comp (p j))

theorem two (h : Spanned L P) (k : Spanned L Q)
    {i : X ⟶ Z} {j : Y ⟶ Z} {r : Z ⟶ X} {s : Z ⟶ Y} {i' : X' ⟶ Z'} {j' : Y' ⟶ Z'}
    (p : P.Pairs S i i') (q : Q.Pairs S j j') (t : r ≫ i + s ≫ j = 𝟙 Z) :
    Spanned L S := by
  intro n f
  simpa only [assoc,← Preadditive.comp_add,t,comp_id] using
    ((h n (f ≫ r)).comp (show P.Lifts S i from ⟨_,p⟩)).add
      ((k n (f ≫ s)).comp (show Q.Lifts S j from ⟨_,q⟩))

theorem three (h : Spanned L P) (k : Spanned L Q) (m : Spanned L S)
    {i : X ⟶ R} {j : Y ⟶ R} {l : Z ⟶ R} {r : R ⟶ X} {s : R ⟶ Y} {v : R ⟶ Z}
    {i' : X' ⟶ R'} {j' : Y' ⟶ R'} {l' : Z' ⟶ R'}
    (p : P.Pairs T i i') (q : Q.Pairs T j j') (b : S.Pairs T l l')
    (t : r ≫ i + s ≫ j + v ≫ l = 𝟙 R) : Spanned L T := by
  intro n f
  simpa only [assoc,← Preadditive.comp_add,t,comp_id] using
    (((h n (f ≫ r)).comp (show P.Lifts T i from ⟨_,p⟩)).add
      ((k n (f ≫ s)).comp (show Q.Lifts T j from ⟨_,q⟩))).add
      ((m n (f ≫ v)).comp (show S.Lifts T l from ⟨_,b⟩))

variable {k : Type*} [Field k] [Linear k C] (d : SchurGenerators k I C)
    (same : d.obj = V)
include d same

theorem mul_left (P : TensorLink F X X') (q : Spanned L Q)
    (h : ∀ i, Spanned L (P.mul (L i))) : Spanned L (P.mul Q) := by
  subst V
  intro i f
  obtain ⟨n,a,r,s,t⟩ := d.generate Y
  have e : ∑ j, (f ≫ X ◁ r j) ≫ X ◁ s j = f := by
    simp only [assoc,← whiskerLeft_comp,← Preadditive.comp_sum,← whiskerLeft_sum,t,whiskerLeft_id,
      comp_id]
  rw [← e]
  apply lift_sum
  intro j
  obtain ⟨g,w⟩ := q (a j) (s j)
  exact (h (a j) i _).comp ⟨_,w.left P⟩

variable [Linear k D] [MonoidalLinear k C] [MonoidalLinear k D] [F.Linear k]

theorem generator (L : ∀ i, TensorLink F (V i) (W i)) (n : I) :
    Spanned L (L n) := by
  subst V
  intro i f
  by_cases t : i = n
  · subst i
    obtain ⟨c,rfl⟩ := d.scalar_end n f
    exact (L n).lift_id.smul c
  · rw [d.orthogonal t f]
    exact (L i).lift_zero (L n)

end Spanned
end CatLib.TensorLink
