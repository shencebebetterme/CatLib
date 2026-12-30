/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:47:02 +08:00
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import CatLib.CategoryTheory.Monoidal.TensorRightComparison

/-! # Recognizing morphisms on right tensor factors

Composition and whiskering preserve the image of the right regular
representation. The unit and associator identities let us change
the presentation of the source or target without changing the
underlying natural transformation.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorRightComparison
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]
    {F G H : C ⥤ C} {X Y Z : C}

def IsMap (u : F ≅ tensorRight X) (v : G ≅ tensorRight Y) (b : F ⟶ G) : Prop :=
  ∃ f : X ⟶ Y, transport u v f = b

variable {u : F ≅ tensorRight X} {v : G ≅ tensorRight Y} {w : H ≅ tensorRight Z}
  {b : F ⟶ G} {c : G ⟶ H}

namespace IsMap

theorem basic (u : F ≅ tensorRight X) (v : G ≅ tensorRight Y) (f : X ⟶ Y) :
    IsMap u v (transport u v f) := ⟨f,rfl⟩

theorem comp (p : IsMap u v b) (q : IsMap v w c) :
    IsMap u w (b ≫ c) := by
  obtain ⟨f,rfl⟩ := p
  obtain ⟨g,rfl⟩ := q
  exact ⟨_,(compose u v w f g).symm⟩

theorem left (p : IsMap u v b) (w : H ≅ tensorRight Z) :
    IsMap (prod w u) (prod w v) (Functor.whiskerLeft H b) := by
  obtain ⟨f,rfl⟩ := p
  exact ⟨_,(TensorRightComparison.left u v w f).symm⟩

theorem right (p : IsMap u v b) (w : H ≅ tensorRight Z) :
    IsMap (prod u w) (prod v w) (Functor.whiskerRight b H) := by
  obtain ⟨f,rfl⟩ := p
  exact ⟨_,(TensorRightComparison.right u v w f).symm⟩

theorem rebracket {X' : C} {u' : F ≅ tensorRight X'}
    (p : IsMap u v b) (q : IsMap u' u (𝟙 F)) : IsMap u' v b := by
  simpa using q.comp p

theorem retarget {Y' : C} {v' : G ≅ tensorRight Y'}
    (p : IsMap u v b) (q : IsMap v v' (𝟙 G)) : IsMap u v' b := by
  simpa using p.comp q

theorem assoc (u : F ≅ tensorRight X) (v : G ≅ tensorRight Y) (w : H ≅ tensorRight Z) :
    IsMap (prod (prod u v) w) (prod u (prod v w)) (𝟙 _) := ⟨_,association u v w⟩

theorem assoc_inv (u : F ≅ tensorRight X) (v : G ≅ tensorRight Y) (w : H ≅ tensorRight Z) :
    IsMap (prod u (prod v w)) (prod (prod u v) w) (𝟙 _) := ⟨_,association_inv u v w⟩

theorem unit_left (u : F ≅ tensorRight X) :
    IsMap (prod (unit C) u) u (𝟙 _) := ⟨_,left_unit u⟩

theorem unit_left_inv (u : F ≅ tensorRight X) :
    IsMap u (prod (unit C) u) (𝟙 _) := ⟨_,left_unit_inv u⟩

theorem unit_right (u : F ≅ tensorRight X) :
    IsMap (prod u (unit C)) u (𝟙 _) := ⟨_,right_unit u⟩

theorem unit_right_inv (u : F ≅ tensorRight X) :
    IsMap u (prod u (unit C)) (𝟙 _) := ⟨_,right_unit_inv u⟩

section Linear
variable {k : Type*} [Field k] [Preadditive C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C]
  {x y z : F ⟶ G}

/-- A nonzero right translation spans the image when the space of parameters is a line. -/
theorem line (d : Module.finrank k (X ⟶ Y) = 1)
    (p : IsMap u v x) (nz : x ≠ 0) (h : IsMap u v b) :
    ∃ a : k, b = a • x := by
  obtain ⟨f,rfl⟩ := p
  obtain ⟨g,rfl⟩ := h
  have ne : f ≠ 0 := by rintro rfl; exact nz (zero u v)
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (show g ∈ Submodule.span k {f} by rw [(finrank_eq_one_iff_of_nonzero f ne).mp d]; trivial)
  exact ⟨a,by rw [← ha,smul]⟩

/-- In multiplicity three it suffices to check independence after applying the right action. -/
theorem three (d : Module.finrank k (X ⟶ Y) = 3)
    (p : IsMap u v x) (q : IsMap u v y) (r : IsMap u v z)
    (indep : ∀ a b c : k, a • x + b • y + c • z = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (h : IsMap u v b) : ∃ a₀ a₁ a₂ : k, b = a₀ • x + a₁ • y + a₂ • z := by
  obtain ⟨f,rfl⟩ := p
  obtain ⟨g,rfl⟩ := q
  obtain ⟨j,rfl⟩ := r
  obtain ⟨m,rfl⟩ := h
  have li : LinearIndependent k ![f,g,j] := by
    rw [Fintype.linearIndependent_iff]
    intro a eq i
    rw [Fin.sum_univ_three] at eq
    have e := congrArg (transport u v) eq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      add,smul,zero] at e
    obtain ⟨e₀,e₁,e₂⟩ := indep _ _ _ e
    fin_cases i <;> assumption
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp
    (show m ∈ Submodule.span k (Set.range ![f,g,j]) by
      rw [li.span_eq_top_of_card_eq_finrank (by simp [d])]; trivial)
  rw [Fin.sum_univ_three] at ha
  exact ⟨a 0,a 1,a 2,by rw [← ha,add,add,smul,smul,smul]; rfl⟩

end Linear
end IsMap

theorem identity_ne_zero [Preadditive C] [MonoidalPreadditive C]
    (u : F ≅ tensorRight X) (nz : 𝟙 X ≠ 0) : 𝟙 F ≠ 0 := by
  intro h
  exact nz (injective u u (by rw [identity,zero,h]))

end CatLib.TensorRightComparison
