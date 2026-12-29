/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:35:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Nerve

/-! # Transporting a simplex along arbitrary edge identifications
-/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalSimplex

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]

/-- A change of edge representatives transports the tetrahedral equation. -/
theorem square_of_change {M N P L R T M' N' P' L' R' T' : B}
    {a : M ⊗ N ⟶ L} {b : L ⊗ P ⟶ T} {c : N ⊗ P ⟶ R} {d : M ⊗ R ⟶ T}
    {a' : M' ⊗ N' ⟶ L'} {b' : L' ⊗ P' ⟶ T'} {c' : N' ⊗ P' ⟶ R'} {d' : M' ⊗ R' ⟶ T'}
    {u : M ⟶ M'} {v : N ⟶ N'} {w : P ⟶ P'} {s : L ⟶ L'} {t : R ⟶ R'} {y : T ⟶ T'} [Mono y]
    (ha : a ≫ s = (u ⊗ₘ v) ≫ a') (hb : b ≫ y = (s ⊗ₘ w) ≫ b')
    (hc : c ≫ t = (v ⊗ₘ w) ≫ c') (hd : d ≫ y = (u ⊗ₘ t) ≫ d')
    (he : a' ▷ P' ≫ b' = (α_ M' N' P').hom ≫ M' ◁ c' ≫ d') :
    a ▷ P ≫ b = (α_ M N P).hom ≫ M ◁ c ≫ d := by
  apply (cancel_mono y).mp
  simp only [Category.assoc, hb, hd, whiskerRight_comp_tensorHom_assoc,
    whiskerLeft_comp_tensorHom_assoc, ha, hc]
  rw [← tensorHom_comp_whiskerRight_assoc,he,associator_naturality_assoc,
    tensorHom_comp_whiskerLeft_assoc]

variable (F : A ⥤ B) [F.Monoidal] [F.Faithful] {M N P L R T : A}

/-- A faithful strong monoidal functor reflects tetrahedral equations. -/
theorem square_of_map {a : M ⊗ N ⟶ L} {b : L ⊗ P ⟶ T} {c : N ⊗ P ⟶ R} {d : M ⊗ R ⟶ T}
    (h : (μ F M N ≫ F.map a) ▷ F.obj P ≫ μ F L P ≫ F.map b =
      (α_ (F.obj M) (F.obj N) (F.obj P)).hom ≫
        F.obj M ◁ (μ F N P ≫ F.map c) ≫ μ F M R ≫ F.map d) :
    a ▷ P ≫ b = (α_ M N P).hom ≫ M ◁ c ≫ d := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp] at h
  rw [← associativity_assoc,← F.map_comp,cancel_epi,cancel_epi] at h
  exact F.map_injective h

variable [F.Full] {X Y Z : B}

/-- A base triangle is uniquely recovered from the upper product and the
names of its edges under a fully faithful monoidal functor. -/
theorem existsUnique_triangle (a : X ⊗ Y ⟶ Z) (e : F.obj M ⟶ X) (f : F.obj N ⟶ Y)
    (g : F.obj P ⟶ Z) [IsIso g] :
    ∃! v : M ⊗ N ⟶ P, (μ F M N ≫ F.map v) ≫ g = (e ⊗ₘ f) ≫ a := by
  let v := F.preimage (inv (μ F M N) ≫ (e ⊗ₘ f) ≫ a ≫ inv g)
  have h : (μ F M N ≫ F.map v) ≫ g = (e ⊗ₘ f) ≫ a := by simp [v]
  refine ⟨v,h,fun w hw => F.map_injective ?_⟩
  exact (cancel_epi _).mp ((cancel_mono g).mp (hw.trans h.symm))

end CatLib.MonoidalSimplex
