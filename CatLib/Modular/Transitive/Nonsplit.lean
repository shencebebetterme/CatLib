/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:40:43 +08:00
-/
module

public import CatLib.Modular.Transitive.EvenLine

/-! # The nonsplit family at levels 4m+2 -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter SlTwo SlTwo.SU2 ClosedSimpleClasses
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    {r : RibbonStructure C} {k : ℕ} {z : ℂ}
local notation "Iₖ" => Fin (k / 2 + 1)
local notation "Sub" => ClosedSimpleClasses ℂ C
local notation "Z" => ClosedSimpleClasses.centralizer (⊤ : ClosedSimpleClasses ℂ C)
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "d" => ribbonSimpleDimension r
local notation "S" => r.sMatrix ℂ
set_option backward.isDefEq.respectTransparency false
namespace Profile
variable (P : Profile r k z) {m : ℕ}
include P

theorem slight (level : k = 4*m+2) : IsSlightlyDegenerate ℂ C := by
  have ev : k % 2 = 0 := by omega
  apply slight_of_line _ (P.last_fp ev) (P.last_dim ev)
  · rw [P.spin,EvenRows.last_spin level,map_neg,map_one]
  · intro i
    obtain ⟨j,rfl⟩ := P.label.surjective i
    rw [P.center ev (by omega),← P.unit,P.label.injective.eq_iff,P.label.injective.eq_iff]
  · rw [← P.unit]
    intro h
    have a := congrArg Fin.val (P.label.injective h)
    change k/2 = 0 at a
    omega

theorem s_simple (level : k = 4*m+2) (pos : 0 < m) : SSimple (⊤ : Sub) :=
  EvenRows.simple P.table P.unit (by omega) (P.center (by omega) (by omega))

theorem nonsplit (level : k = 4*m+2) (pos : 0 < m) {A : Sub} (gen : A ⊔ Z = ⊤) : A = ⊤ :=
  EvenRows.nonsplit P.table P.unit (by omega) (P.center (by omega) (by omega)) gen

theorem super_iff (level : k = 4*m+2) (pos : 0 < m) :
    SuperAction r ↔ ∃ x : ℕ, 1 ≤ x ∧ m = 2^x - 1 := by
  constructor
  · intro h
    obtain ⟨x,eq⟩ := (P.orbit level).mp h.move
    refine ⟨x,?_,by omega⟩
    by_contra! b
    rw [show x = 0 by omega,pow_zero] at eq
    omega
  rintro ⟨x,_,eq⟩
  exact ⟨P.slight level,(P.orbit level).mpr ⟨x,by omega⟩⟩

end Profile

/-- All choices of the Galois automorphism are allowed. The category and
ribbon are unchanged, with the scalar action transported along σ. -/
def even_conjugate {D : Type 1} [Category.{0} D] [FusionCategory ℂ D] [BraidedCategory D]
    (s : RibbonStructure D) (e : Iₖ ≃ SimpleClass D) (unit : e 0 = fusionUnitClass ℂ)
    (t : categoryTable ℂ e = evenTable k)
    (dim : ∀ i, ribbonSimpleDimension s (e i) = (qdim k (evenWeight k i):ℂ))
    (b : ∀ i, twistScalar ℂ s (e i) = twist k (evenWeight k i))
    (σ : ℂ ≃ₐ[ℚ] ℂ) :
    letI := FusionCategory.conjugate (C := D) σ.toRingEquiv
    letI := BraidedFusionCategory.ofExisting ℂ D
    Profile s k (σ (phase k ^ 2)) := by
  have f (i j l : Iₖ) := conjugate_fusionMultiplicity σ.toRingEquiv (e i).rep (e j).rep (e l).rep
  have a (i) := (Tadpole.conjugate_dim s σ.toRingEquiv (e i)).trans (congrArg σ (dim i))
  have c (i) := (Tadpole.conjugate_twist s σ.toRingEquiv (e i)).trans (congrArg σ (b i))
  let := FusionCategory.conjugate (C := D) σ.toRingEquiv
  let := BraidedFusionCategory.ofExisting ℂ D
  have table : categoryTable ℂ e = evenTable k := by
    rw [← t]
    funext i j l
    exact f i j l
  exact ⟨e,unit,table,σ,rfl,a,c⟩

/-- The three structural assertions and the exact transitivity criterion. -/
def NonsplitSeries (r : RibbonStructure C) (m : ℕ) : Prop :=
  IsSlightlyDegenerate ℂ C ∧ SSimple (⊤ : Sub) ∧
  (∀ A : Sub, A ⊔ Z = ⊤ → A = ⊤) ∧
  (SuperAction r ↔ ∃ x : ℕ, 1 ≤ x ∧ m = 2^x - 1)

/-- Ng–Wang–Zhang 7.14 and 7.15 for the even subcategory of SU(2)
and each of its Galois conjugates. -/
theorem nonsplit_family {m : ℕ} (level : k = 4*m+2) (pos : 0 < m) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    letI := FusionCategory.conjugate (C := EvenPart k) σ.toRingEquiv
    letI := BraidedFusionCategory.ofExisting ℂ (EvenPart k)
    letI := Fintype.ofEquiv _ (evenLabels k)
    NonsplitSeries (evenRibbon k) m := by
  let P := even_conjugate (evenRibbon k) (evenLabels k) (evenLabels_zero k)
    (even_categoryTable k) (even_dim k) (even_twist k) σ
  let := FusionCategory.conjugate (C := EvenPart k) σ.toRingEquiv
  let := BraidedFusionCategory.ofExisting ℂ (EvenPart k)
  let := Fintype.ofEquiv _ (evenLabels k)
  exact ⟨P.slight level,P.s_simple level pos,fun _ => P.nonsplit level pos,P.super_iff level pos⟩

/-- Every allowed parameter modulo 8(m+1) acts on the chosen quantum
parameter by the indicated power. -/
theorem nonsplit_power {m l : ℕ} (level : k = 4*m+2) (pos : 0 < m)
    (cop : l.Coprime (8*(m+1))) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (phase k) = phase k ^ l ∧
      (letI := FusionCategory.conjugate (C := EvenPart k) σ.toRingEquiv
       letI := BraidedFusionCategory.ofExisting ℂ (EvenPart k)
       letI := Fintype.ofEquiv _ (evenLabels k)
       NonsplitSeries (evenRibbon k) m) := by
  rw [show 8*(m+1) = 2*(k+2) by omega] at cop
  obtain ⟨σ,a⟩ := CyclotomicProjection.power_automorphism (by omega) cop.symm
  exact ⟨σ,a _ (by rw [pow_mul,(phase_primitive k).pow_eq_one]),nonsplit_family level pos σ⟩

end CatLib.Transitive
