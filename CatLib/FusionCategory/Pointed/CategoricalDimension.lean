/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:01:57 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.PairingNorm
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses

/-! # The intrinsic dimension of a pointed category

Compare the triangle identities for the two duality pairings on an
invertible object. Their closure scalars multiply to one over any
field. Thus the global dimension is the order of the grading group.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {k C : Type*} [Field k] [Category* C] [FusionCategory k C]

theorem IsTensorInvertible.squaredNorm_eq_one {X : C} [Simple X] (h : IsTensorInvertible X)
    (s : X ≅ (doubleDual C).obj X) : squaredNormOfIso k s = 1 := by
  let Y := (Xᘁ : C)
  obtain ⟨_,_⟩ := h.pairing_isIso Y
  let a := (inferInstance : ExactPairing X Y)
  let b := reversePairing s
  have ev : b.evaluation' = pairingTrace k a b • inv (η_ X Y) := by
    apply (cancel_epi (η_ X Y)).mp
    rw [Linear.comp_smul,IsIso.hom_inv_id]
    exact pairingTrace_asHom k a b
  have co : b.coevaluation' = pairingTrace k b a • inv (ε_ X Y) := by
    apply (cancel_mono (ε_ X Y)).mp
    rw [Linear.smul_comp,IsIso.inv_hom_id]
    exact pairingTrace_asHom k b a
  have eq : whiskerRightIso (asIso (η_ X Y)) X ≪≫ α_ X Y X ≪≫
      whiskerLeftIso X (asIso (ε_ X Y)) = λ_ X ≪≫ (ρ_ X).symm :=
    Iso.ext (ExactPairing.evaluation_coevaluation X Y)
  have back : X ◁ inv (ε_ X Y) ≫ (α_ X Y X).inv ≫ inv (η_ X Y) ▷ X =
      (ρ_ X).hom ≫ (λ_ X).inv := by
    simpa only [Iso.trans_inv,Iso.symm_inv,whiskerRightIso_inv,whiskerLeftIso_inv,
      asIso_inv,Category.assoc] using congrArg Iso.inv eq
  have t := b.coevaluation_evaluation'
  rw [co,ev,MonoidalLinear.whiskerLeft_smul,MonoidalLinear.smul_whiskerRight,
    Linear.comp_smul,Linear.smul_comp,Linear.comp_smul,smul_smul,mul_comm,back] at t
  have nz : (ρ_ X).hom ≫ (λ_ X).inv ≠ 0 := by
    intro h0
    apply id_nonzero X
    simpa using congrArg (fun f => (ρ_ X).inv ≫ f ≫ (λ_ X).hom) h0
  rw [← pairingNorm_reverse k s]
  exact smul_left_injective k nz (t.trans (one_smul k _).symm)

theorem categoricalDimOfIso_of_pointed (pt : IsPointedTensorCategory (C := C))
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    categoricalDimOfIso k s = (Nat.card (Skeleton C)ˣ : k) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let := FusionCategory.simpleUnit (k := k) (C := C)
  have one (i) : squaredNormOfIso k (s i) = 1 := (pt i.rep inferInstance).squaredNorm_eq_one (s i)
  rw [← Nat.card_congr (simpleClassEquivTensorUnits pt), Nat.card_eq_fintype_card]
  simp [categoricalDimOfIso,one]

end CatLib
