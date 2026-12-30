/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:57:48 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurNormalization
public import CatLib.TensorCategory.FreeModule.CentralFull

/-! # Intrinsic normalization for connected Q-systems

A strictly positive convolution idempotent on a connected normalized
Q-system is the identity. This makes every algebra isomorphism between
such Q-systems unitary, without choosing bases or simple decompositions.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category MonoidalCategory MonObj CStarCategory DaggerCategory
open UnitaryMonoidalCategory QuantumSchur Limits
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 980000
variable {C : Type*} [Category* C] [UFC C] {A B : C} [MonObj A] [MonObj B]

namespace IsNormalizedQSystem

theorem unique_idempotent (h : IsNormalizedQSystem A)
    (d : Module.finrank ℂ (𝟙_ C ⟶ A) = 1) {x : A ⟶ A} (hx : Positive x)
    [IsIso x] (e : convolution x x = x) : x = 𝟙 A := by
  let : Simple (RightModules.regular A) :=
    RightModules.simple_regular_of_finrank_one ℂ A (RightModules.semisimple_of_fusion ℂ h.separable _) d
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  have s : ScalarUnit C := TensorCategory.bijective_algebraMap_end_of_simple ℂ (𝟙_ C)
  have n := TensorCategory.one_ne_zero_of_finrank_eq_one ℂ d
  have nx := regular_end_ne_zero x
  have p : Positive (𝟙 A) := ⟨𝟙 A,by simp⟩
  let u := convolution (𝟙 A) x
  let : IsIso u := convolution_iso p hx
  have nu := regular_end_ne_zero u
  obtain ⟨c,hc,a⟩ := fixed_ray hx e (positive p hx) nu (by rw [convolution_assoc,e])
  have k : convolution (𝟙 A) (𝟙 A) = 𝟙 A := by simpa [convolution] using h.special
  have b : convolution (𝟙 A) x = x := by
    apply smul_right_injective _ (Complex.ofReal_ne_zero.mpr hc.ne')
    dsimp only
    rw [← convolution_smul,← a,← convolution_assoc,k]
  have q := b.symm.trans (id_convolution s h.frobenius d n x)
  have l : rightHaar s A x / mass s A = 1 := by
    apply smul_left_injective ℂ nx
    dsimp only
    conv_rhs => rw [one_smul,← e]
    conv_rhs => arg 1; rw [q]
    rw [smul_convolution,b]
  exact q.trans (by rw [l,one_smul])

/-- The squared modulus of any algebra map out of a normalized
Q-system is an idempotent for the target convolution. -/
theorem modulus_idempotent (h : IsNormalizedQSystem A) (f : A ⟶ B) [IsMonHom f] :
    convolution (dagger f ≫ f) (dagger f ≫ f) = dagger f ≫ f := by
  have e : convolution (𝟙 A) (𝟙 A) = 𝟙 A := by simpa [convolution] using h.special
  simpa only [e,id_comp] using convolution_push f (𝟙 A) (𝟙 A)

/-- Surjective algebra maps to connected normalized Q-systems are coisometries. -/
theorem coisometry (h : IsNormalizedQSystem A) (g : IsNormalizedQSystem B)
    (d : Module.finrank ℂ (𝟙_ C ⟶ B) = 1) (f : A ⟶ B) [IsMonHom f] [Epi f] :
    dagger f ≫ f = 𝟙 B := by
  have p : Positive (dagger f ≫ f) := by
    simpa only [dagger_dagger] using positive_square (dagger f)
  let := mono_dagger_of_epi f
  let : Mono (dagger f ≫ f) := by
    have q : Positive (𝟙 A) := ⟨𝟙 A,by simp⟩
    simpa only [id_comp,dagger_dagger] using q.mono_sandwich (dagger f)
  let := isIso_of_mono_end ℂ (dagger f ≫ f)
  exact g.unique_idempotent d p (h.modulus_idempotent f)

theorem unitary (h : IsNormalizedQSystem A) (g : IsNormalizedQSystem B)
    (d : Module.finrank ℂ (𝟙_ C ⟶ B) = 1) (i : A ≅ B) [IsMonHom i.hom] :
    IsUnitaryIso i :=
  (cancel_mono i.hom).mp ((h.coisometry g d i.hom).trans i.inv_hom_id.symm)

end IsNormalizedQSystem


namespace QuantumSchur

/-- A connected separable algebra has an intrinsic strictly positive
convolution idempotent. In particular the construction by the Perron
eigenline agrees with every choice of normalized coordinates. -/
theorem existsUnique_idempotent (A : C) [MonObj A] (sep : IsSeparableAlgebraObject A)
    (d : Module.finrank ℂ (𝟙_ C ⟶ A) = 1) :
    ∃! x : A ⟶ A, Positive x ∧ IsIso x ∧ convolution x x = x := by
  let : Simple (RightModules.regular A) :=
    RightModules.simple_regular_of_finrank_one ℂ A (RightModules.semisimple_of_fusion ℂ sep _) d
  obtain ⟨i,h⟩ := exists_normalized_of_simple A
  have k (x : A ⟶ A) (p : Positive x) [IsIso x] (e : convolution x x = x) :
      dagger i.hom ≫ x ≫ i.hom = 𝟙 A := by
    let : IsIso (dagger i.hom) := inferInstanceAs (IsIso (daggerIso i).hom)
    have q : Positive (dagger i.hom ≫ x ≫ i.hom) := by
      simpa only [dagger_dagger] using p.sandwich (dagger i.hom)
    have t := @convolution_push C _ _ _ _ _ _ A _ A (MonObj.ofIso i) i.hom
      (isMonHom_ofIso i) x x
    rw [e] at t
    let := MonObj.ofIso i
    exact IsNormalizedQSystem.unique_idempotent h d q t
  obtain ⟨x,p,m,e⟩ := exists_idempotent A
  refine ⟨x,⟨p,m,e⟩,?_⟩
  rintro y ⟨q,n,f⟩
  let : IsIso (dagger i.hom) := inferInstanceAs (IsIso (daggerIso i).hom)
  exact (cancel_mono i.hom).mp ((cancel_epi (dagger i.hom)).mp ((k _ q f).trans (k _ p e).symm))

/-- The change of coordinates between any two Q-system normalizations is
unitary. The target objects need not be definitionally equal. -/
theorem unitary_comparison {B D : C} (i : A ≅ B) (j : A ≅ D)
    (d : Module.finrank ℂ (𝟙_ C ⟶ A) = 1)
    (h : letI := MonObj.ofIso i; IsNormalizedQSystem B)
    (g : letI := MonObj.ofIso j; IsNormalizedQSystem D) : IsUnitaryIso (i.symm ≪≫ j) := by
  let Y : Mon C := { X := B, mon := MonObj.ofIso i }
  let Z : Mon C := { X := D, mon := MonObj.ofIso j }
  let e : Mon.mk A ≅ Y := @Mon.mkIso' C _ _ A B _ (MonObj.ofIso i) i (isMonHom_ofIso i)
  let f : Mon.mk A ≅ Z := @Mon.mkIso' C _ _ A D _ (MonObj.ofIso j) j (isMonHom_ofIso j)
  have n : Module.finrank ℂ (𝟙_ C ⟶ D) = 1 :=
    (LinearEquiv.finrank_eq (Linear.homCongr ℂ (Iso.refl (𝟙_ C)) j)).symm.trans d
  let := MonObj.ofIso j
  let := MonObj.ofIso i
  let : IsMonHom (i.symm ≪≫ j).hom := inferInstanceAs (IsMonHom (e.symm ≪≫ f).hom.hom)
  exact IsNormalizedQSystem.unitary h g n _

theorem metric_unique {B D : C} (i : A ≅ B) (j : A ≅ D)
    (d : Module.finrank ℂ (𝟙_ C ⟶ A) = 1)
    (h : letI := MonObj.ofIso i; IsNormalizedQSystem B)
    (g : letI := MonObj.ofIso j; IsNormalizedQSystem D) :
    i.hom ≫ dagger i.hom = j.hom ≫ dagger j.hom := by
  have e := (unitary_comparison i j d h g).dagger_hom
  change dagger (i.inv ≫ j.hom) = j.inv ≫ i.hom at e
  rw [dagger_comp] at e
  have k := congrArg (fun t => j.hom ≫ t ≫ dagger i.hom) e
  simpa only [assoc,dagger_inv_comp_dagger_hom,comp_id,Iso.hom_inv_id_assoc] using k.symm

end QuantumSchur
end CatLib
