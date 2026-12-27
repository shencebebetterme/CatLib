/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Associator

/-! # Tensor unit for a fusion table with multiplicities

The unit is the homogeneous line in the distinguished degree. The left and
right unitors act by scalar multiplication on the unique surviving summand.
-/

@[expose] public section

universe z
noncomputable section

open CatLib CatLib.FusionChannels
open CategoryTheory

namespace CatLib.FusionMultiplicity.Rules

variable {I : Type z} {M : Type} [DecidableEq M] [DecidableEq I] (N : Rules I M)
variable (k : Type z) [Field k]

/-- The homogeneous line concentrated in the unit degree. -/
abbrev tensorUnit := GradedVec.line k N.unit

variable {k}

/-- The canonical generator of the homogeneous unit line. -/
def unitGenerator : Fiber (N.tensorUnit k) N.unit := fun _ ↦ 1

/-- The coefficient of a vector in the homogeneous unit line. -/
def unitCoeff : Fiber (N.tensorUnit k) N.unit →ₗ[k] k :=
  LinearMap.proj ⟨rfl⟩

@[simp] theorem unitCoeff_generator : N.unitCoeff (N.unitGenerator (k := k)) = 1 := rfl

theorem unitCoeff_smul_generator (u : Fiber (N.tensorUnit k) N.unit) :
    N.unitCoeff u • N.unitGenerator = u := by
  funext p
  change u ⟨rfl⟩ * 1 = u p
  rw [mul_one]

variable [Fintype I] [Fintype M]

/-- On the unit channel, the left unitor multiplies the right input by a scalar. -/
def leftUnitorHom (X : GradedVec k I) : N.tensor (N.tensorUnit k) X ⟶ X :=
  hom fun c ↦ N.desc _ X c fun a b _ ↦
    if ha : a = N.unit then by
      subst a
      exact if hb : b = c then by
        subst b
        exact (LinearMap.lsmul k (Fiber X c)).comp N.unitCoeff
      else 0
    else 0

/-- On the unit channel, the right unitor multiplies the left input by a scalar. -/
def rightUnitorHom (X : GradedVec k I) : N.tensor X (N.tensorUnit k) ⟶ X :=
  hom fun c ↦ N.desc X _ c fun a b _ ↦
    if hb : b = N.unit then by
      subst b
      exact if ha : a = c then by
        subst a
        exact ((LinearMap.lsmul k (Fiber X c)).comp N.unitCoeff).flip
      else 0
    else 0

@[simp] theorem leftUnitorHom_pure (X : GradedVec k I) (c : I)
    (u : Fiber (N.tensorUnit k) N.unit) (x : Fiber X c) :
    component (N.leftUnitorHom X) c (N.pure _ X N.unit c c N.unitSlot u x) = N.unitCoeff u • x := by
  simp [leftUnitorHom, N.unit_left]

@[simp] theorem rightUnitorHom_pure (X : GradedVec k I) (c : I)
    (x : Fiber X c) (u : Fiber (N.tensorUnit k) N.unit) :
    component (N.rightUnitorHom X) c (N.pure X _ c N.unit c N.unitSlot x u) = N.unitCoeff u • x := by
  simp [rightUnitorHom, N.unit_right]

/-- The left unit isomorphism sends a homogeneous unit vector tensored with
`x` to its scalar multiple of `x`. -/
def leftUnitor (X : GradedVec k I) : N.tensor (N.tensorUnit k) X ≅ X where
  hom := N.leftUnitorHom X
  inv := hom fun c ↦ N.pure _ X N.unit c c N.unitSlot N.unitGenerator
  hom_inv_id := by
    apply hom_ext
    intro c
    apply N.tensor_ext
    intro a b i hab u x
    by_cases ha : N.unit = a
    · subst a
      obtain ⟨hbc, rfl⟩ : b = c ∧ i = N.unitSlot := by simpa [N.unit_left] using hab
      subst b
      simp only [component_comp, component_hom, leftUnitorHom_pure, map_smul, component_id]
      rw [← LinearMap.smul_apply, ← map_smul, unitCoeff_smul_generator]
    · have hz : u = 0 := @Subsingleton.elim _ (GradedVec.line_off k ha) _ _
      simp [hz]
  inv_hom_id := by
    apply hom_ext
    intro c
    ext x
    simp

/-- The right unit isomorphism sends `x` tensored with the unit generator to `x`. -/
def rightUnitor (X : GradedVec k I) : N.tensor X (N.tensorUnit k) ≅ X where
  hom := N.rightUnitorHom X
  inv := hom fun c ↦ (N.pure X _ c N.unit c N.unitSlot).flip N.unitGenerator
  hom_inv_id := by
    apply hom_ext
    intro c
    apply N.tensor_ext
    intro a b i hab x u
    by_cases hb : N.unit = b
    · subst b
      obtain ⟨hac, rfl⟩ : a = c ∧ i = N.unitSlot := by simpa [N.unit_right] using hab
      subst a
      simp only [component_comp, component_hom, rightUnitorHom_pure, LinearMap.flip_apply,
        map_smul, component_id]
      rw [← map_smul, unitCoeff_smul_generator]
    · have hz : u = 0 := @Subsingleton.elim _ (GradedVec.line_off k hb) _ _
      simp [hz]
  inv_hom_id := by
    apply hom_ext
    intro c
    ext x
    simp

@[simp] theorem leftUnitor_inv_apply (X : GradedVec k I) (c : I) (x : Fiber X c) :
    component (N.leftUnitor X).inv c x = N.pure _ X N.unit c c N.unitSlot N.unitGenerator x := rfl

@[simp] theorem rightUnitor_inv_apply (X : GradedVec k I) (c : I) (x : Fiber X c) :
    component (N.rightUnitor X).inv c x = N.pure X _ c N.unit c N.unitSlot x N.unitGenerator := rfl

theorem leftUnitor_naturality {X Y : GradedVec k I} (f : X ⟶ Y) :
    N.tensorHom (𝟙 (N.tensorUnit k)) f ≫ (N.leftUnitor Y).hom = (N.leftUnitor X).hom ≫ f := by
  apply hom_ext
  intro c
  apply N.tensor_ext
  intro a b i hab u x
  by_cases ha : N.unit = a
  · subst a
    obtain ⟨hbc, rfl⟩ : b = c ∧ i = N.unitSlot := by simpa [N.unit_left] using hab
    subst b
    simp [leftUnitor]
  · have hz : u = 0 := @Subsingleton.elim _ (GradedVec.line_off k ha) _ _
    simp [hz]

theorem rightUnitor_naturality {X Y : GradedVec k I} (f : X ⟶ Y) :
    N.tensorHom f (𝟙 (N.tensorUnit k)) ≫ (N.rightUnitor Y).hom = (N.rightUnitor X).hom ≫ f := by
  apply hom_ext
  intro c
  apply N.tensor_ext
  intro a b i hab x u
  by_cases hb : N.unit = b
  · subst b
    obtain ⟨hac, rfl⟩ : a = c ∧ i = N.unitSlot := by simpa [N.unit_right] using hab
    subst a
    simp [rightUnitor]
  · have hz : u = 0 := @Subsingleton.elim _ (GradedVec.line_off k hb) _ _
    simp [hz]

/-- The triangle identity reduces on homogeneous tensors to the unit normalization
of the recoupling matrix. -/
theorem triangle (A : N.Recoupling k) (X Y : GradedVec k I) :
    assocHom A X (N.tensorUnit k) Y ≫ N.tensorHom (𝟙 X) (N.leftUnitor Y).hom =
      N.tensorHom (N.rightUnitor X).hom (𝟙 Y) := by
  apply hom_ext
  intro d
  apply N.tensor_ext
  intro t b j htb v y
  let L := component (assocHom A X (N.tensorUnit k) Y ≫
    N.tensorHom (𝟙 X) (N.leftUnitor Y).hom) d
  let R := component (N.tensorHom (N.rightUnitor X).hom (𝟙 Y)) d
  let insert := (N.pure (N.tensor X (N.tensorUnit k)) Y t b d j).flip y
  change (L.comp insert) v = (R.comp insert) v
  apply DFunLike.congr_fun _ v
  apply N.tensor_ext
  intro a z i haz x u
  by_cases hz : N.unit = z
  · subst z
    obtain ⟨hat, rfl⟩ : a = t ∧ i = N.unitSlot := by simpa [N.unit_right] using haz
    subst t
    change component (_ ≫ _) d (N.pure _ Y a b d j (N.pure X _ a N.unit a N.unitSlot x u) y) =
      component (N.tensorHom _ _) d (N.pure _ Y a b d j (N.pure X _ a N.unit a N.unitSlot x u) y)
    rw [component_comp, assocHom_pure]
    simp [A.triangle a b d j htb, leftUnitor, rightUnitor]
  · have hu : u = 0 := @Subsingleton.elim _ (GradedVec.line_off k hz) _ _
    simp [hu]

end CatLib.FusionMultiplicity.Rules
