/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:35:37 +08:00
-/
module

public import CatLib.FusionCategory.Witt.DiagonalGenerators
public import CatLib.FusionCategory.Center.MugerNondegenerate

/-! # Self-centralization of the diagonal

The modular law lets us check maximality by intersecting with the
positive and negative sections separately. On either section, centralizing
the diagonal reduces to ordinary centralization downstairs. This gives
the inclusion needed in EGNO 9.14.14 without a separate dimension count.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

section
variable {k C : Type*} [Field k] [Category* C] [BraidedFusionCategory k C]

/-- A nonzero centralizing right factor may be cancelled from a product. -/
theorem Centralizes.cancel_right (k : Type*) [Field k] {V : Type*} [Category* V]
    [BraidedFusionCategory k V] {Z X Y : V} (h : Centralizes Z (X ⊗ Y))
    (c : Centralizes Z Y) (nz : 𝟙 Y ≠ 0) : Centralizes Z X := by
  let := FusionCategory.simpleUnit (C := V) k
  let := (coevaluation_mono_evaluation_epi Y (Yᘁ : V) nz).1
  let := (tensorLeftAdjunction X (Xᘁ : V)).isRightAdjoint
  let := (tensorLeftAdjunction Z (Zᘁ : V)).isRightAdjoint
  let : Mono (X ◁ η_ Y (Yᘁ : V)) := (tensorLeft X).map_mono _
  let f := (ρ_ X).inv ≫ X ◁ η_ Y (Yᘁ : V) ≫ (α_ X Y (Yᘁ : V)).inv
  let : Mono f := by unfold f; infer_instance
  let : Mono (Z ◁ f) := (tensorLeft Z).map_mono f
  exact (h.symm.tensor_left (c.symm.dual_left (D := (Yᘁ : V)))).symm.of_mono_right f

/-- A nonzero centralizing left factor may be cancelled from a product. -/
theorem Centralizes.cancel_left (k : Type*) [Field k] {V : Type*} [Category* V]
    [BraidedFusionCategory k V] {Z X Y : V} (h : Centralizes Z (X ⊗ Y))
    (c : Centralizes Z X) (nz : 𝟙 X ≠ 0) : Centralizes Z Y :=
  (h.of_mono_right (β_ Y X).hom).cancel_right k c nz

variable [IsAlgClosed k] [CharZero k]
local notation "Sub" => ClosedSimpleClasses k C

/-- In a nondegenerate category it suffices to test a symmetric subcategory
for self-centralization on a pair of mutually centralizing sections. -/
theorem ClosedSimpleClasses.eq_centralizer_of_intersections [Fintype (SimpleClass C)]
    (nd : IsMugerNondegenerate C) (D N : Sub) (sym : D.centralizer ≤ D)
    (a : D ⊓ N ≤ D.centralizer) (b : D ⊓ N.centralizer ≤ D.centralizer) :
    D = D.centralizer := by
  have le : D ≤ D.centralizer ⊔ N := by
    rw [← (D.centralizer ⊔ N).doubleCentralizer_of_ambient_nondegenerate nd, le_centralizer_iff,
      centralizer_sup, D.doubleCentralizer_of_ambient_nondegenerate nd]
    exact b
  exact (inf_eq_left.mpr le).symm.trans ((inf_sup_of_le _ _ D sym).trans (sup_eq_left.mpr a))
end

namespace FusionCenter
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
variable {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C] [BraidedFusionCategory k C]
local instance centerDiagonalCriterion : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k _
local notation "P" => Center.ofBraided C
local notation "R" => reverseBraided (A := C)
local notation "N" => negativeClasses k C

omit [IsAlgClosed k] [CharZero k] in
private theorem section_eq (Z : Center C) (a : HalfBraiding Z.1)
    (h : ∀ X, (Z.2.β X).hom = (a.β X).hom) : Z = ⟨Z.1, a⟩ := by
  rcases Z with ⟨Y,b⟩
  apply congrArg (fun t : HalfBraiding Y => (⟨Y,t⟩ : Center C))
  cases a
  cases b
  congr
  funext X
  exact Iso.ext (h X)

variable (L : ClosedSimpleClasses k C)
local notation "D" => centralizerClasses k (DiagonalGenerator L)

private theorem generator_mem {Z : Center C} (h : DiagonalGenerator L Z) :
    (D).centralizer.property Z := by
  rw [ClosedSimpleClasses.centralizer, centralizerClasses_property, centralizerClasses_property]
  exact fun T ht => (ht Z h).symm

variable [Fintype (SimpleClass C)]

/-- A negative lift centralizing all the diagonal generators belongs to
the negative copy of L′. -/
theorem diagonal_inf_negative : D ⊓ N ≤ (D).centralizer := by
  rw [← ClosedSimpleClasses.property_le_iff, ClosedSimpleClasses.property_inf]
  intro Z hz
  obtain ⟨hz, hn⟩ := hz
  rw [centralizerClasses_property] at hz
  have n := (negativeClasses_property Z).mp hn
  have eq : Z = (R).obj Z.1 := section_eq Z _ n
  apply generator_mem L
  suffices h : L.centralizer.property Z.1 by
    exact eq.symm ▸ DiagonalGenerator.negative _ h
  rw [ClosedSimpleClasses.centralizer, centralizerClasses_property, braidedCentralizer_iff_simples]
  intro X s hx
  have c := hz _ (.diagonal X s hx)
  have nz : 𝟙 ((P).obj X) ≠ 0 := fun h => id_nonzero X (congrArg Center.Hom.f h)
  have t := c.cancel_left k ((centralizes_positive_iff ..).mpr (n X)) nz
  rw [eq] at t
  exact (centralizes_negative_negative ..).mp t

/-- A positive lift centralizing all the diagonal generators belongs to
the positive copy of L′. -/
theorem diagonal_inf_positive : D ⊓ (N).centralizer ≤ (D).centralizer := by
  rw [← ClosedSimpleClasses.property_le_iff, ClosedSimpleClasses.property_inf]
  intro Z hz
  obtain ⟨hz, hp⟩ := hz
  rw [centralizerClasses_property] at hz
  rw [ClosedSimpleClasses.centralizer, centralizerClasses_property] at hp
  have p (X : C) : Centralizes Z ((R).obj X) :=
    hp _ ((negativeClasses_property _).mpr (fun _ => rfl))
  have eq : Z = (P).obj Z.1 := section_eq Z _ (fun X => (centralizes_negative_iff ..).mp (p X))
  apply generator_mem L
  suffices h : L.centralizer.property Z.1 by
    exact eq.symm ▸ DiagonalGenerator.positive _ h
  rw [ClosedSimpleClasses.centralizer, centralizerClasses_property, braidedCentralizer_iff_simples]
  intro X s hx
  have c := hz _ (.diagonal X s hx)
  have nz : 𝟙 ((R).obj X) ≠ 0 := fun h => id_nonzero X (congrArg Center.Hom.f h)
  have t := c.cancel_right k (p X) nz
  rw [eq] at t
  exact (centralizes_iff_braiding ..).mpr ((centralizes_positive_iff ..).mp t)

/-- The subcategory generated by the two lifts of L′ and the diagonal
of L is its own centralizer. -/
theorem diagonal_selfCentralizing (sym : L.centralizer ≤ L) (adj : L.adjoint ≤ L.centralizer) :
    D = (D).centralizer := by
  let := SimpleClass.fintype k (Center C)
  apply ClosedSimpleClasses.eq_centralizer_of_intersections (isMugerNondegenerate_center k) _ (N) _
    (diagonal_inf_negative L) (diagonal_inf_positive L)
  rw [← ClosedSimpleClasses.property_le_iff, ClosedSimpleClasses.centralizer,
    centralizerClasses_property, centralizerClasses_property]
  intro Z hz Y hy
  exact hz Y (fun _ h => DiagonalGenerator.centralizes L sym adj hy h)

end FusionCenter
end CatLib
