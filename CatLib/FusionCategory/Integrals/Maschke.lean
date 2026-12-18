/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:14:18 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.Trivial
public import CatLib.FusionCategory.Characters.Semisimplicity

/-! # Maschke's theorem for categorical integrals -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "A" => Sigma.fst (I.obj (𝟙_ C))
local notation "m" => Center.Hom.f (MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "u₀" => Center.Hom.f (MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)

variable [IsAlgClosed k]

include a in
/-- The canonical action on a projective cover of the unit can factor
through the augmentation only if the unit is projective. -/
theorem projective_of_trivial (P : SimpleProjectiveCovers C) (i : SimpleClass C)
    (e : i.rep ≅ 𝟙_ C)
    (triv : adjointAction k a (P.obj i) = ε₀ ▷ P.obj i ≫ (λ_ _).hom) : Projective (𝟙_ C) := by
  have z := kills_cover k a P i triv (𝟙 _) (kernel.ι (P.π i)) (fun _ => kernel.condition _)
  rw [comp_id] at z
  let := (P.isCover i).epi
  let := Abelian.mono_of_kernel_ι_eq_zero (P.π i) z
  let := isIso_of_mono_of_epi (P.π i)
  exact Projective.of_iso (asIso (P.π i) ≪≫ e) (P.isCover i).projective

variable {t : 𝟙_ C ⟶ (I.obj (𝟙_ C)).1}

include k in
theorem semisimple_of_augmentation (h : UnitIntegral a t) (nz : t ≫ ε₀ ≠ 0) :
    ∀ X : C, IsFiniteSemisimple X := by
  let := RingCategory.simpleUnit (C := C) k
  let i := SimpleClass.of (𝟙_ C)
  let e := SimpleClass.repOfIso (𝟙_ C)
  let P := SimpleProjectiveCovers.choose k C
  let q := P.π i ≫ e.hom
  let := (P.isCover i).epi
  have : Epi q := by unfold q; infer_instance
  let : Simple ((𝟭 C).obj (𝟙_ C)) := RingCategory.simpleUnit k
  have := (isIso_iff_nonzero _).mpr nz
  have he : Epi (operate k a t (P.obj i) ≫ P.π i) := by
    have eq : (operate k a t (P.obj i) ≫ P.π i) ≫ e.hom = q ≫ t ≫ ε₀ := by
      rw [assoc, ← operate_natural, operate_one]
    rw [((Iso.eq_comp_inv e).mpr eq)]
    infer_instance
  have := (P.isCover i).epi_of_comp k (operate k a t (P.obj i))
  let := isIso_of_epi_end k (operate k a t (P.obj i))
  exact (projective_unit_iff_semisimple k).mp
    (projective_of_trivial k a P i e (trivial_of_iso k a h _))

include k in
theorem augmentation_of_semisimple (h : UnitIntegral a t) (nz : t ≠ 0)
    (ss : ∀ X : C, IsFiniteSemisimple X) : t ≫ ε₀ ≠ 0 := by
  intro z
  let : IsFusionCategory k C := { semisimple := ss }
  let := FusionCategory.ofExisting k C
  let P := FusionCategory.simpleCovers (C := C) k
  let := projective_of_semisimple ss (𝟙_ C)
  let s := split_of_isAlgClosed C k
  apply nz
  apply (actionCoordinates k a P s (𝟙_ C)).injective
  rw [map_zero]
  funext i
  have ht : operate k a t i.rep = 0 := by
    have sq := operate_square k a h i.rep
    rw [z] at sq
    simp at sq
    by_contra ne
    have := (isIso_iff_nonzero _).mpr ne
    exact ne ((cancel_epi (operate k a t i.rep)).mp (by rw [sq,comp_zero]))
  apply (cancel_mono (ρ_ i.rep).hom).mp
  have b := actionCoordinates_head k a P s (𝟙_ C) t i
  change _ ≫ (ρ_ i.rep).hom ≫ 𝟙 i.rep = _ at b
  rw [comp_id] at b
  rw [b, Pi.zero_apply, zero_comp]
  apply (cancel_epi (λ_ i.rep).inv).mp
  rw [comp_zero]
  exact ht

include k in
/-- Shimizu, Theorem 4.12, for either handedness. -/
theorem maschke {D : C} (hD : IsDistinguishedObject D) {x : 𝟙_ C ⟶ (I.obj D).1}
    (h : Integral a x) (nz : x ≠ 0) :
    x ≫ a.counit.app D ≠ 0 ↔ ∀ X : C, IsFiniteSemisimple X := by
  let := hD.1
  let := RingCategory.simpleUnit (C := C) k
  constructor
  · intro ne
    let : Simple ((𝟭 C).obj D) := hD.1
    let := (isIso_iff_nonzero _).mpr ne
    let i := asIso (x ≫ a.counit.app D)
    apply semisimple_of_augmentation k a (h.toUnit a i.inv)
    rw [unit_augmentation, ← assoc, show (x ≫ _) ≫ i.inv = _ from i.hom_inv_id]
    exact id_nonzero _
  · intro ss z
    let : IsFusionCategory k C := { semisimple := ss }
    let := FusionCategory.ofExisting k C
    obtain ⟨i⟩ := hD.nonempty_iso k (FusionCategory.isUnimodular k)
    have n : x ≫ (I.map i.hom).f ≠ 0 := by
      intro eq
      apply nz
      apply (cancel_mono ((Center.forget C).map (I.map i.hom))).mp
      rw [zero_comp]
      exact eq
    apply augmentation_of_semisimple k a (h.toUnit a i.hom) n ss
    rw [unit_augmentation, ← assoc, z, zero_comp]

end CatLib.FusionCenter.Integrals
