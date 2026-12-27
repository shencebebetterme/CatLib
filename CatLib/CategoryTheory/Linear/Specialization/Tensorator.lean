/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:05:55 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Specialization.Naturality

/-!
# Descent of tensorators and braided structures

For a fixed additive functor on a semisimple category, the existence of
a braided monoidal structure after scalar extension of the target implies
the existence of one over the original algebraically closed field.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarExtension
open CategoryTheory MonoidalCategory Filter Functor.LaxMonoidal Functor.Monoidal
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {K L C D : Type*} [Field K] [Field L] [Algebra K L]
    [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    [Category* D] [Preadditive D] [Linear K D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear K D]
local notation "J" => of K L D

theorem of_whiskerLeft (X : D) {Y Z : D} (f : Y ⟶ Z) :
    (J).map (X ◁ f) = (J).obj X ◁ (J).map f := by
  change (1 : L) ⊗ₜ[K] (X ◁ f) = (1 * 1 : L) ⊗ₜ[K] (𝟙 X ⊗ₘ f)
  rw [one_mul,id_tensorHom]

theorem of_whiskerRight {X Y : D} (f : X ⟶ Y) (Z : D) :
    (J).map (f ▷ Z) = (J).map f ▷ (J).obj Z := by
  change (1 : L) ⊗ₜ[K] (f ▷ Z) = (1 * 1 : L) ⊗ₜ[K] (f ⊗ₘ 𝟙 Z)
  rw [one_mul,tensorHom_id]

variable (F : C ⥤ D) [F.Additive] [HasSimpleBiproducts C] [Finite (SimpleClass C)]

local notation "H" => F ⋙ J
namespace Specializes

omit [Finite (SimpleClass C)] in
theorem tensorator [(H).Monoidal] {A : Subalgebra K L} {φ : A →ₐ[K] K}
    (h : ∀ i j : SimpleClass C, CanSpecialize φ (μIso H i.rep j.rep))
    (X Y : C) : CanSpecialize φ (μIso H X Y) := by
  refine CanSpecialize.of_simple (F ⋙ tensorRight (F.obj Y)) (tensorRight Y ⋙ F)
    (fun X => μIso H X Y) ?_ ?_ X
  · intro V W f
    change (J).map (F.map f ▷ F.obj Y) ≫ _ = _
    rw [of_whiskerRight]
    exact μ_natural_left H f Y
  · intro i
    refine CanSpecialize.of_simple (F ⋙ tensorLeft (F.obj i.rep)) (tensorLeft i.rep ⋙ F)
      (fun Y => μIso H i.rep Y) ?_ (h i) Y
    intro V W f
    change (J).map (F.obj i.rep ◁ F.map f) ≫ _ = _
    rw [of_whiskerLeft]
    exact μ_natural_right H i.rep f

variable (K L) [IsAlgClosed K]

theorem exists_tensorators [(H).Monoidal] :
    ∃ (A : Subalgebra K L) (φ : A →ₐ[K] K) (e : 𝟙_ D ≅ F.obj (𝟙_ C))
      (m : ∀ X Y, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)),
      Specializes φ (ε H) e.hom ∧ ∀ X Y, Specializes φ (μ H X Y) (m X Y).hom := by
  obtain ⟨s,h,t⟩ := ((eventually_iso (εIso H)).and
    (eventually_all.mpr fun i : SimpleClass C => eventually_all.mpr fun j : SimpleClass C =>
      eventually_iso (μIso H i.rep j.rep))).exists
  obtain ⟨φ⟩ := point (K:=K) s
  obtain ⟨e,he⟩ := (h φ).iso
  choose m hm using fun X Y => (tensorator F (φ:=φ) (fun i j => t i j φ) X Y).iso
  exact ⟨_,φ,e,m,he,hm⟩

end Specializes

variable (K L) [IsAlgClosed K] [BraidedCategory C] [BraidedCategory D]

/-- Reflection of the existence of braided tensor structures. The same
point specializes the unit, binary tensorators and their inverses. -/
theorem nonempty_braided [(H).Braided] : Nonempty F.Braided := by
  obtain ⟨A,φ,e,m,he,hm⟩ := Specializes.exists_tensorators K L F
  let c : F.CoreMonoidal :=
    { εIso := e
      μIso := m
      μIso_hom_natural_left := fun f Y =>
        (((Specializes.constant φ (F.map f)).right _).comp (hm _ _)).eq
          ((hm _ _).comp (.constant φ (F.map (f ▷ Y)))) (μ_natural_left H f Y)
      μIso_hom_natural_right := fun X f =>
        (((Specializes.constant φ (F.map f)).left _).comp (hm _ _)).eq
          ((hm _ _).comp (.constant φ (F.map (X ◁ f)))) (μ_natural_right H X f)
      associativity := fun X Y Z =>
        (((hm X Y).right _).comp ((hm _ _).comp (.constant φ (F.map (α_ X Y Z).hom)))).eq
          ((Specializes.constant φ (α_ _ _ _).hom).comp (((hm _ _).left _).comp (hm _ _)))
          (Functor.LaxMonoidal.associativity H X Y Z)
      left_unitality := fun X =>
        (Specializes.constant φ (λ_ _).hom).eq
          ((he.right _).comp ((hm _ _).comp (.constant φ (F.map (λ_ X).hom))))
          (left_unitality H X)
      right_unitality := fun X =>
        (Specializes.constant φ (ρ_ _).hom).eq
          ((he.left _).comp ((hm _ _).comp (.constant φ (F.map (ρ_ X).hom))))
          (right_unitality H X) }
  let := c.toMonoidal
  refine ⟨{ braided := fun X Y => ?_ }⟩
  exact ((hm X Y).comp (.constant φ (F.map (β_ X Y).hom))).eq
    ((Specializes.constant φ (β_ _ _).hom).comp (hm Y X))
    (Functor.LaxBraided.braided (F := H) X Y)

end CatLib.ScalarExtension
