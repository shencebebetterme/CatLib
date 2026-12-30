/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:53:57 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.LeftStrict

/-! # The Gram determinant of an associator

On a triple with equal outer factors, the forward hexagon contains the
same reassociation on both sides. Its Gram determinants cancel. Hence on
every multiplicity space the remaining associator preserves volume, and
on multiplicity-one channels it preserves the inner product. No unitary
monoidal structure is used.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace DaggerCategory
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  (S : C) {X Y Z : C}

/-- Determinant of the Gram operator acting by postcomposition on maps out of S. -/
def gramDet (e : X ≅ Y) : ℂ :=
  LinearMap.det (Linear.rightComp ℂ S (e.hom ≫ dagger e.hom))

theorem gramDet_unitary {e : X ≅ Y} (h : IsUnitaryIso e) : gramDet S e = 1 := by
  rw [gramDet,h.dagger_hom,e.hom_inv_id]
  convert LinearMap.det_id (A := ℂ) (M := S ⟶ X) using 2
  ext
  simp

theorem gramDet_trans (e : X ≅ Y) (d : Y ≅ Z) :
    gramDet S (e ≪≫ d) = gramDet S e * gramDet S d := by
  let i := Linear.homCongr ℂ (Iso.refl S) e.symm
  unfold gramDet
  rw [← LinearMap.det_conj (Linear.rightComp ℂ S (d.hom ≫ dagger d.hom)) i,
    ← LinearMap.det_comp]
  congr 1
  ext f
  simp only [i,LinearMap.comp_apply,LinearEquiv.coe_coe,Linear.homCongr_apply,
    Linear.homCongr_symm_apply,Iso.refl_inv,Iso.refl_hom,Iso.symm_hom,Iso.symm_inv,
    Category.id_comp,Linear.rightComp_apply,Iso.trans_hom,dagger_comp,Category.assoc,
    Iso.inv_hom_id_assoc]

theorem gramDet_ne_zero (e : X ≅ Y) : gramDet S e ≠ 0 := by
  have a := gramDet_trans S e e.symm
  rw [Iso.self_symm_id,gramDet_unitary S (IsUnitaryIso.refl _)] at a
  exact left_ne_zero_of_mul (a ▸ one_ne_zero)

theorem gram_eq_id_of_finrank_one (e : X ≅ Y)
    (h : gramDet S e = 1) (n : Module.finrank ℂ (S ⟶ X) = 1) (f : S ⟶ X) :
    f ≫ e.hom ≫ dagger e.hom = f := by
  obtain ⟨c,u,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one n
    (Linear.rightComp ℂ S (e.hom ≫ dagger e.hom))
  rw [gramDet,u,LinearMap.det_smul,n,pow_one,LinearMap.det_id,mul_one] at h
  simpa only [Linear.rightComp_apply,h,one_smul,LinearMap.id_apply] using LinearMap.congr_fun u f

variable [MonoidalCategory C] [BraidedCategory C]
  (t : ∀ {X Y U V : C} (f : X ⟶ Y) (g : U ⟶ V), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)
  (b : ∀ X Y : C, IsUnitaryIso (β_ X Y))

include t b in
theorem gramDet_hexagon (X Y Z : C) :
    gramDet S (α_ X Y Z) * gramDet S (α_ Y Z X) = gramDet S (α_ Y X Z) := by
  have l : IsUnitaryIso (whiskerLeftIso Y (β_ X Z)) := by
    change dagger (Y ◁ (β_ X Z).hom) = Y ◁ (β_ X Z).inv
    rw [← id_tensorHom,t,DaggerCategory.dagger_id,(b X Z).dagger_hom,id_tensorHom]
  have r : IsUnitaryIso (whiskerRightIso (β_ X Y) Z) := by
    change dagger ((β_ X Y).hom ▷ Z) = (β_ X Y).inv ▷ Z
    rw [← tensorHom_id,t,DaggerCategory.dagger_id,(b X Y).dagger_hom,tensorHom_id]
  have h : α_ X Y Z ≪≫ β_ X (Y ⊗ Z) ≪≫ α_ Y Z X =
      whiskerRightIso (β_ X Y) Z ≪≫ α_ Y X Z ≪≫ whiskerLeftIso Y (β_ X Z) :=
    Iso.ext (hexagon_forward X Y Z)
  simpa only [gramDet_trans,gramDet_unitary S (b X (Y ⊗ Z)),gramDet_unitary S l,
    gramDet_unitary S r,one_mul,mul_one] using congrArg (gramDet S) h

include t b in
theorem gramDet_associator (X Y : C) : gramDet S (α_ X Y X) = 1 :=
  mul_right_cancel₀ (gramDet_ne_zero S (α_ Y X X))
    ((gramDet_hexagon S t b X Y X).trans (one_mul _).symm)

include t in
omit [BraidedCategory C] [Preadditive C] [Linear ℂ C] in
private theorem left_unitary (U : C) {e : X ≅ Y} (u : IsUnitaryIso e) :
    IsUnitaryIso (whiskerLeftIso U e) := by
  change dagger (U ◁ e.hom) = U ◁ e.inv
  rw [← id_tensorHom,t,dagger_id,u.dagger_hom,id_tensorHom]

include t b in
theorem gramDet_associator_of_unitary (X Y Z : C) {e : Z ≅ X} (u : IsUnitaryIso e) :
    gramDet S (α_ X Y Z) = 1 := by
  have h : whiskerLeftIso (X ⊗ Y) e ≪≫ α_ X Y X =
      α_ X Y Z ≪≫ whiskerLeftIso X (whiskerLeftIso Y e) :=
    Iso.ext (associator_naturality_right X Y e.hom)
  simpa only [gramDet_trans,gramDet_associator S t b,
    gramDet_unitary S (left_unitary t (X ⊗ Y) u),
    gramDet_unitary S (left_unitary t X (left_unitary t Y u)),one_mul,mul_one]
      using congrArg (gramDet S) h.symm

include t in
omit [BraidedCategory C] in
theorem gramDet_whiskerLeft [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C]
    (U : C) (e : X ≅ Y) :
    gramDet S (whiskerLeftIso U e) = gramDet (Uᘁ ⊗ S) e := by
  let i := tensorLeftHomLinearEquiv ℂ S U (Uᘁ : C) X
  let m := e.hom ≫ dagger e.hom
  have h : (U ◁ e.hom) ≫ dagger (U ◁ e.hom) = U ◁ m := by
    rw [← id_tensorHom,t,dagger_id,id_tensorHom,id_tensorHom,← whiskerLeft_comp]
  unfold gramDet
  rw [whiskerLeftIso_hom,h,← LinearMap.det_conj (Linear.rightComp ℂ (Uᘁ ⊗ S) m) i]
  congr 1
  ext f
  change f ≫ (tensorLeft U).map m = i (i.symm f ≫ m)
  have a : i (i.symm f ≫ m) = i (i.symm f) ≫ (tensorLeft U).map m :=
    tensorLeftHomEquiv_naturality (Y := U) (i.symm f) m
  rw [a,i.apply_symm_apply]

end DaggerCategory

open DaggerCategory

section Fusion
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [CStarCategory C]
  [BraidedCategory C]
  (t : ∀ {X Y U V : C} (f : X ⟶ Y) (g : U ⟶ V), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)
  (b : ∀ X Y : C, IsUnitaryIso (β_ X Y))
  (l : ∀ X : C, IsUnitaryIso (λ_ X)) (r : ∀ X : C, IsUnitaryIso (ρ_ X))

omit [BraidedCategory C] in
theorem isUnitaryIso_of_gramDet_of_multiplicity_free {X Y : C} (e : X ≅ Y)
    (h : ∀ S : C, gramDet S e = 1)
    (n : ∀ i : SimpleClass C, Module.finrank ℂ (i.rep ⟶ X) ≤ 1) :
    IsUnitaryIso e := by
  apply (cancel_epi e.hom).mp
  rw [e.hom_inv_id]
  apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k := ℂ) X)
  intro i f
  change f ≫ e.hom ≫ dagger e.hom = f ≫ 𝟙 X
  rw [Category.comp_id]
  by_cases z : f = 0
  · simp [z]
  exact gram_eq_id_of_finrank_one i.rep e (h _)
    ((n i).antisymm (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,z⟩)) f

include t b in
theorem associator_unitary_of_multiplicity_free (X Y Z : C) (e : Z ≅ X)
    (n : ∀ i : SimpleClass C, Module.finrank ℂ (i.rep ⟶ (X ⊗ Y) ⊗ Z) ≤ 1) :
    IsUnitaryIso (α_ X Y Z) :=
  isUnitaryIso_of_gramDet_of_multiplicity_free _ (fun S =>
    gramDet_associator_of_unitary S t b X Y Z (CStarCategory.phase_unitary e)) n

namespace Strictification

include t b l r in
/-- Appending a final copy of a letter to any of its powers preserves the
Gram determinant on every channel, even in the presence of multiplicities. -/
theorem gramDet_append_letter (X S : C) (n : ℕ) :
    gramDet S (appendIso (List.replicate n X) [X]) = 1 := by
  induction n generalizing S with
  | zero => exact gramDet_unitary S (l _)
  | succ n ih =>
    rw [List.replicate_succ,appendIso,gramDet_trans,
      gramDet_associator_of_unitary S t b X _ (eval [X]) (r X),
      gramDet_whiskerLeft _ t,ih,one_mul]

/-- A word of copies of a single object. -/
abbrev repeatedLetter (X : C) (n : ℕ) : Words C := List.replicate n X

include t b l r in
/-- In the strict model the left arrow may mix all paths in two tensor
powers. Only the enlarged products must be multiplicity-free. -/
theorem tensor_powers_letter_adj {X Y : C} {m n : ℕ}
    (u : ∀ i : SimpleClass C, Module.finrank ℂ
      (i.rep ⟶ eval (List.replicate m X) ⊗ eval [X]) ≤ 1)
    (v : ∀ i : SimpleClass C, Module.finrank ℂ
      (i.rep ⟶ eval (List.replicate n Y) ⊗ eval [Y]) ≤ 1)
    (f : repeatedLetter X m ⟶ repeatedLetter Y n) (g : letter X ⟶ letter Y) :
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g :=
  word_tensor_dagger_of_unitary t
    (isUnitaryIso_of_gramDet_of_multiplicity_free _
      (fun S => gramDet_append_letter t b l r X S m) u)
    (isUnitaryIso_of_gramDet_of_multiplicity_free _
      (fun S => gramDet_append_letter t b l r Y S n) v) f g

end Strictification
end Fusion
end CatLib
