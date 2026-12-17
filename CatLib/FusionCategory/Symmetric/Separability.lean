/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:59:25 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.PositiveOver
public import CatLib.FusionCategory.FrobeniusSeparability
public import CatLib.FusionCategory.Witt.Anisotropic
public import CatLib.CategoryTheory.Monoidal.Duality.DualUniqueness

/-! # Separability of connected symmetric Frobenius algebras

For a perfect pairing `t(ab)`, the Casimir element evaluates to the
Drinfeld trace. Connectedness makes every endomorphism of the regular
right module scalar. Thus a nonzero trace makes `μ ∘ Δ` invertible,
and the normalized comultiplication splits multiplication as a bimodule map.
In a positive symmetric category the trace is `FPdim(A)`.

See Deligne, *Catégories tensorielles*, and Etingof–Gelaki–Nikshych–Ostrik,
*Tensor Categories*, §§7.8 and 9.11.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits MonObj
set_option backward.isDefEq.respectTransparency false

/-- A nonzero endomorphism in a one-dimensional endomorphism space is
invertible, with inverse a scalar multiple of the identity. -/
theorem isIso_of_finrank_one_end (k : Type*) [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {X : C} (dim : Module.finrank k (X ⟶ X) = 1)
    {f : X ⟶ X} (hf : f ≠ 0) : IsIso f := by
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one dim hf (𝟙 X)
  exact ⟨⟨a • 𝟙 X, by rw [Linear.comp_smul, Category.comp_id, ha],
    by rw [Linear.smul_comp, Category.id_comp, ha]⟩⟩

namespace FrobeniusPairing

/-- A duality with cap `μ ≫ t` makes the associated transpose `A ⟶ Aᘁ`
invertible by uniqueness of right duals. -/
theorem isIso_toDual_of_pairing {C : Type*} [Category* C] [MonoidalCategory C]
    {A : C} [MonObj A] [HasRightDual A] (t : A ⟶ 𝟙_ C) (p : ExactPairing A A)
    (cap : p.evaluation' = μ[A] ≫ t) : IsIso (toDual t) := by
  let q := (inferInstance : ExactPairing A (Aᘁ))
  have hh : toDual t = (rightDualIso p q).hom := by
    apply (cancel_mono (λ_ (Aᘁ : C)).inv).mp
    have ev := rightDualIso_evaluation p q
    rw [cap] at ev
    rw [toDual, Category.assoc, Iso.hom_inv_id, Category.comp_id, ← ev]
    exact tensorRightHomEquiv_whiskerRight_comp_evaluation (rightDualIso p q).hom
  rw [hh]
  infer_instance

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]

/-- A bimodule map `s : A ⟶ A ⊗ A` with `μ ∘ s ≠ 0` can be normalized
to a section whenever `dim Hom(𝟙,A) = 1`. -/
theorem separable_of_connected_comultiplication (B : Mon C)
    (connected : Module.finrank k (𝟙_ C ⟶ B.X) = 1) (s : B.X ⟶ B.X ⊗ B.X)
    (hs : IsBimoduleComultiplication s) (nz : s ≫ μ[B.X] ≠ 0) :
    IsSeparableAlgebraObject B.X := by
  let d := Bimodule.comultiplicationHom B s hs
  let p := d ≫ Bimodule.multiplicationCover B
  have nr : p.f ≠ 0 := fun z => nz (congrArg Monad.Algebra.Hom.f z)
  let : IsIso p.f := isIso_of_finrank_one_end k
    ((RightModules.regularEndLinearEquiv k B.X).finrank_eq.trans connected) nr
  let : IsIso p := Monad.algebra_iso_of_iso _ p
  apply (Bimodule.separable_iff_split_multiplicationCover B).2
  exact IsSplitEpi.mk' ⟨inv p ≫ d, by rw [Category.assoc]; exact IsIso.inv_hom_id p⟩

/-- Connectedness and a perfect form suffice for separability of a
commutative algebra with nonzero Drinfeld trace. -/
theorem separable_of_connected_pairing [BraidedCategory C] (A : C) [MonObj A] [IsCommMonObj A]
    (connected : Module.finrank k (𝟙_ C ⟶ A) = 1) (t : A ⟶ 𝟙_ C) [IsIso (toDual t)]
    (hn : (leftQuantumTrace (drinfeldIso A).hom).asHom ≠ 0) :
    IsSeparableAlgebraObject A := by
  let : ExactPairing A A := exactPairing t
  have cap : ε_ A A = μ[A] ≫ t := toDual_evaluation t
  apply separable_of_connected_comultiplication k (Mon.mk A) connected (comul A) (comul_bimodule t cap)
  intro z
  apply hn
  rw [← casimir_trace t]
  change η_ A A ≫ μ[A] ≫ t = 0
  change comul A ≫ μ[A] = 0 at z
  rw [← unit_comul, Category.assoc, ← Category.assoc (comul A), z, zero_comp, comp_zero]

end FrobeniusPairing

/-- A nonunit simple constituent prevents a connected étale algebra from
being isomorphic to the trivial algebra, hence prevents anisotropy. -/
theorem IsConnectedEtaleAlgebraObject.not_anisotropic {k : Type*} [Field k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C] {A : C} [MonObj A]
    (h : IsConnectedEtaleAlgebraObject k A) (i : SimpleClass C) (hi : i ≠ fusionUnitClass k)
    (f : i.rep ⟶ A) (hf : f ≠ 0) : ¬ IsCompletelyAnisotropic k C := by
  intro an
  obtain ⟨e⟩ := an A h
  let j := fusionUnitClass (C := C) k
  let u : A ≅ j.rep := (Mon.forget C).mapIso e.symm ≪≫ (fusionUnitClassRepIso k).symm
  have nz : f ≫ u.hom ≠ 0 := fun z => hf ((cancel_mono u.hom).mp (by rw [z, zero_comp]))
  let := isIso_of_hom_simple nz
  exact hi (i.of_rep.symm.trans ((SimpleClass.of_eq_iff.mpr ⟨asIso (f ≫ u.hom)⟩).trans j.of_rep))

namespace IsPositiveSymmetricOver
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]
    (pos : IsPositiveSymmetricOver k C)

include pos

/-- In a positive symmetric fusion category the Drinfeld trace of a nonzero
object is nonzero, since its scalar value is `FPdim(X)`. -/
theorem drinfeldTrace_ne_zero (X : C) (hx : ¬ IsZero X) :
    (leftQuantumTrace (drinfeldIso X).hom).asHom ≠ 0 := by
  intro z
  apply pos.dim_ne_zero X hx
  change (TensorCategory.unitEndEquiv C k).symm
    (leftQuantumTrace (𝟙 X ≫ (drinfeldIso X).hom)) = 0
  rw [Category.id_comp, show leftQuantumTrace (drinfeldIso X).hom = 0 from End.ext z, map_zero]

/-- A connected commutative algebra with perfect pairing `t(ab)` is separable. -/
theorem separable_of_pairing (A : C) [MonObj A] [IsCommMonObj A]
    (connected : Module.finrank k (𝟙_ C ⟶ A) = 1) (t : A ⟶ 𝟙_ C)
    [IsIso (FrobeniusPairing.toDual t)] : IsSeparableAlgebraObject A := by
  apply FrobeniusPairing.separable_of_connected_pairing k A connected t
  apply pos.drinfeldTrace_ne_zero
  intro z
  let : Subsingleton (𝟙_ C ⟶ A) := ⟨fun f g => z.eq_of_tgt f g⟩
  exact Nat.zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans connected)

/-- A nonunit simple in a connected commutative algebra with a perfect
form gives a proper connected étale condensation. -/
theorem not_anisotropic_of_pairing (A : C) [MonObj A] [IsCommMonObj A]
    (connected : Module.finrank k (𝟙_ C ⟶ A) = 1) (t : A ⟶ 𝟙_ C)
    [IsIso (FrobeniusPairing.toDual t)] (i : SimpleClass C) (hi : i ≠ fusionUnitClass k)
    (f : i.rep ⟶ A) (hf : f ≠ 0) : ¬ IsCompletelyAnisotropic k C :=
  IsConnectedEtaleAlgebraObject.not_anisotropic
    ⟨⟨inferInstance, pos.separable_of_pairing A connected t⟩, connected⟩ i hi f hf

end IsPositiveSymmetricOver

namespace IsPositiveSymmetric
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]
    (pos : IsPositiveSymmetric C)

include pos

theorem drinfeldTrace_ne_zero (X : C) (hx : ¬ IsZero X) :
    (leftQuantumTrace (drinfeldIso X).hom).asHom ≠ 0 :=
  pos.toOver.drinfeldTrace_ne_zero X hx

theorem separable_of_pairing (A : C) [MonObj A] [IsCommMonObj A]
    (connected : Module.finrank ℂ (𝟙_ C ⟶ A) = 1) (t : A ⟶ 𝟙_ C)
    [IsIso (FrobeniusPairing.toDual t)] : IsSeparableAlgebraObject A :=
  pos.toOver.separable_of_pairing A connected t

theorem not_anisotropic_of_pairing (A : C) [MonObj A] [IsCommMonObj A]
    (connected : Module.finrank ℂ (𝟙_ C ⟶ A) = 1) (t : A ⟶ 𝟙_ C)
    [IsIso (FrobeniusPairing.toDual t)] (i : SimpleClass C) (hi : i ≠ fusionUnitClass ℂ)
    (f : i.rep ⟶ A) (hf : f ≠ 0) : ¬ IsCompletelyAnisotropic ℂ C :=
  pos.toOver.not_anisotropic_of_pairing A connected t i hi f hf

end IsPositiveSymmetric
end CatLib
