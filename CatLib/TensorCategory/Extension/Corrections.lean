/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:58:51 +08:00
-/
module

public import CatLib.TensorCategory.Extension.FourthObstruction

/-! # Classifying scalar corrections up to scalar tensorators

After choosing a pentagon correction, every other correction differs from
it by a three-cocycle. The scalar tensorator equation is precisely the
two-cochain gauge relation, so the classes of corrections are a torsor
for `H³(G,kˣ)`. This classification concerns the fixed graded tensor
bifunctor and scalar changes of the associator.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace CatLib.TensorReassociation
set_option backward.isDefEq.respectTransparency false

namespace GradedStructure
variable {k : Type*} [Field k] {G : Type*} [Group G] {C : Type*}
  [Category* C] [Preadditive C] [Linear k C] {A : TensorReassociation C}
  (D : A.GradedStructure k G)

local infixr:70 " ⊗ " => A.tensor
local infixr:81 " ◁ " => A.left
local infixl:81 " ▷ " => A.right

/-- Successful rescalings, retaining the actual pentagon equation on all objects. -/
abbrev Correction := {j : G → G → G → kˣ // ∀ Z, (D.rescale j).PentagonAt Z}

/-- A scalar tensorator on the identity functor, `J(X,Y) = q(x,y) • 𝟙`. -/
def tensorator (q : G → G → kˣ) (X Y : C) : (X ⊗ Y) ⟶ (X ⊗ Y) :=
  q (D.grade X) (D.grade Y) • 𝟙 _

instance (q : G → G → kˣ) (X Y : C) : IsIso (D.tensorator q X Y) :=
  ⟨D.tensorator q⁻¹ X Y, by simp [tensorator], by simp [tensorator]⟩

@[reassoc] theorem tensorator_naturality (q : G → G → kˣ)
    {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    A.map f g ≫ D.tensorator q X' Y' = D.tensorator q X Y ≫ A.map f g := by
  by_cases hx : D.grade X = D.grade X'
  · by_cases hy : D.grade Y = D.grade Y'
    · simp [tensorator, hx, hy]
    · simp [D.orthogonal g hy, D.map_zero_right]
  · simp [D.orthogonal f hx, D.map_zero_left]

/-- The tensorator intertwines the two actual associators. No unitor
condition is imposed on a tensor bifunctor without unit data. -/
def Intertwines (j l : G → G → G → kˣ) (q : G → G → kˣ) : Prop :=
  ∀ X Y Z, D.tensorator q X Y ▷ Z ≫ D.tensorator q (X ⊗ Y) Z ≫ (D.rescale j).α X Y Z =
    (D.rescale l).α X Y Z ≫ X ◁ D.tensorator q Y Z ≫ D.tensorator q X (Y ⊗ Z)

/-- The associativity square for `J` is equivalent to `j = l * δq`. -/
theorem intertwines_iff (j l : G → G → G → kˣ) (q : G → G → kˣ) :
    D.Intertwines j l q ↔ IsAssociatorGauge j l q := by
  have form (X Y Z : C) :
      D.tensorator q X Y ▷ Z ≫ D.tensorator q (X ⊗ Y) Z ≫ (D.rescale j).α X Y Z =
        (D.rescale l).α X Y Z ≫ X ◁ D.tensorator q Y Z ≫ D.tensorator q X (Y ⊗ Z) ↔
      (j (D.grade X) (D.grade Y) (D.grade Z) *
        (q (D.grade X * D.grade Y) (D.grade Z) * q (D.grade X) (D.grade Y))) • A.α X Y Z =
      (l (D.grade X) (D.grade Y) (D.grade Z) *
        (q (D.grade Y) (D.grade Z) * q (D.grade X) (D.grade Y * D.grade Z))) • A.α X Y Z := by
    simp only [tensorator, D.grade_tensor, D.rescale_α, D.left_smul, D.right_smul,
      Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, left, right, A.map_id,
      Category.comp_id, Category.id_comp]
    erw [A.map_id X (Y ⊗ Z), Category.comp_id]
    simp only [mul_comm, mul_left_comm]
  have scalar (a b c : G) : j a b c = l a b c * associatorCoboundary q a b c ↔
      j a b c * (q (a*b) c * q a b) = l a b c * (q b c * q a (b*c)) := by
    rw [associatorCoboundary, ← mul_div_assoc, eq_div_iff_mul_eq']
  constructor
  · intro h a b c
    obtain ⟨X,rfl,hx⟩ := D.nonempty a
    obtain ⟨Y,rfl,hy⟩ := D.nonempty b
    obtain ⟨Z,rfl,hz⟩ := D.nonempty c
    let := D.iso
    have nz : A.α X Y Z ≠ 0 := by
      intro eq
      apply D.tensor_nonzero (D.tensor_nonzero hx hy) hz
      exact (cancel_mono (A.α X Y Z)).mp (by simpa using eq)
    apply (scalar _ _ _).mpr
    exact Units.ext (smul_left_injective k nz ((form X Y Z).mp (h X Y Z)))
  · intro h X Y Z
    apply (form X Y Z).mpr
    rw [(scalar _ _ _).mp (h _ _ _)]

end GradedStructure

namespace GradedStructure.HasDefect
universe u
variable {k G : Type u} [Field k] [Group G] {C : Type*}
  [Category* C] [Preadditive C] [Linear k C] {A : TensorReassociation C}
  {D : A.GradedStructure k G} {ω : G → G → G → G → kˣ} (h : D.HasDefect ω)

/-- With base correction `j`, the coordinate of `l` is the class of `l / j`. -/
def coordinate (h : D.HasDefect ω) (j l : D.Correction) :
    groupCohomology (trivialAssociatorCoefficients G kˣ) 3 :=
  ((h.correction_ratio_iff j.property l.val).mp l.property).cohomologyClass

/-- Every class in `H³(G,kˣ)` occurs as a ratio of actual corrections. -/
theorem coordinate_surjective (j : D.Correction) : Function.Surjective (h.coordinate j) := by
  intro ξ
  obtain ⟨z,hz,rfl⟩ := exists_associatorCocycle_of_class ξ
  refine ⟨⟨j.val*z, (h.correction_mul_iff j.property z).mpr hz⟩, ?_⟩
  apply (IsAssociatorCocycle.cohomologyClass_eq_iff _ hz).mpr
  exact ⟨1, fun a b c => by simp [associatorCoboundary]⟩

/-- The fibers of these coordinates are exactly the classes related by
scalar tensorators satisfying the associativity diagram. -/
theorem coordinate_eq_iff (j l r : D.Correction) :
    h.coordinate j l = h.coordinate j r ↔ ∃ q, D.Intertwines l.val r.val q := by
  rw [coordinate, coordinate, IsAssociatorCocycle.cohomologyClass_eq_iff]
  unfold AssociatorCohomologous
  apply exists_congr
  intro q
  rw [D.intertwines_iff]
  unfold IsAssociatorGauge
  exact forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => by
    simp only [Pi.div_apply, div_mul_eq_mul_div, div_left_inj]

/-- Scalar corrections modulo scalar tensorators, parametrized by `H³(G,kˣ)`
after choosing one successful correction. -/
def correctionEquiv (h : D.HasDefect ω) (j : D.Correction) :
    Quotient (Setoid.ker (h.coordinate j)) ≃ groupCohomology (trivialAssociatorCoefficients G kˣ) 3 :=
  Setoid.quotientKerEquivOfSurjective _ (h.coordinate_surjective j)

end GradedStructure.HasDefect
end CatLib.TensorReassociation
