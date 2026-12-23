/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:25:49 +08:00
-/
module

public import CatLib.TensorCategory.Module.TraceForm.Normalization

/-! # The normalized symmetric Frobenius structure of a nondegenerate algebra -/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing
open CategoryTheory MonoidalCategory MonObj FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  (p : PivotalStructure C) {A : C} [MonObj A]
local notation "D" => (Aᘁ : C)
local notation "E" => ((Aᘁ : C)ᘁ : C)

variable (A) in
/-- Invertibility of the map Φ in Kong–Runkel (1.1). -/
def Nondegenerate : Prop := IsIso (toDual (regularTrace p A))

variable {p} (h : Nondegenerate p A)

/-- The inverse of the trace pairing identifies the dual with the algebra. -/
def traceIso : A ≅ D := by
  letI : IsIso (toDual (regularTrace p A)) := h
  exact asIso (toDual (regularTrace p A))

@[instance_reducible] def tracePairing : ExactPairing A A :=
  exactPairingCongrRight (traceIso h)

theorem tracePairing_eval :
    (tracePairing h).evaluation' = μ[A] ≫ regularTrace p A := toDual_evaluation _

/-- The coproduct is obtained by inserting the inverse form into multiplication. -/
@[instance_reducible] def canonical : ComonObj A :=
  letI := tracePairing h
  comonObj (regularTrace p A) (tracePairing_eval h)

theorem canonical_frobenius :
    letI := canonical h
    IsFrobeniusAlgebraObject A :=
  letI := tracePairing h
  isFrobenius (regularTrace p A) (tracePairing_eval h)

theorem canonical_normalized : (canonical h).comul ≫ μ[A] = 𝟙 A := by
  let := canonical h
  exact (normalized_iff p (canonical_frobenius h) (trace_symmetric p)).mpr rfl

theorem canonical_comul : (canonical h).comul = regularAction A ≫ A ◁ (traceIso h).inv := by
  let := canonical h
  have w : (canonical h).comul ≫ A ◁ (traceIso h).hom = regularAction A :=
    comul_action (canonical_frobenius h)
  rw [← w,Category.assoc,← whiskerLeft_comp,Iso.hom_inv_id,whiskerLeft_id,Category.comp_id]

theorem canonical_counit : (canonical h).counit = (traceIso h).hom ≫ (η[A])ᘁ := by
  have mate : (η[A])ᘁ ▷ (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom = D ◁ η[A] ≫ ε_ A D :=
    rightAdjointMate_comp_evaluation η[A]
  have unit : (ρ_ D).hom ≫ (η[A])ᘁ = D ◁ η[A] ≫ ε_ A D :=
    (rightUnitor_naturality (rightAdjointMate η[A])).symm.trans mate
  change regularTrace p A = toDual (regularTrace p A) ≫ (η[A])ᘁ
  apply (cancel_epi (ρ_ A).hom).mp
  rw [← rightUnitor_naturality_assoc,unit,← whisker_exchange_assoc,
    toDual_evaluation,MonObj.mul_one_assoc]

include h in
theorem separable : IsSeparableAlgebraObject A :=
  ⟨(canonical h).comul,canonical_frobenius h,canonical_normalized h⟩

variable (p A) in
/-- Kong–Runkel, Lemma 2.3(i–ii), with no semisimplicity assumption. -/
theorem nondegenerate_iff :
    Nondegenerate p A ↔ ∃ c : ComonObj A, @IsFrobeniusAlgebraObject C _ _ A _ c ∧
      Symmetric p (toDual c.counit) ∧ c.comul ≫ μ[A] = 𝟙 A := by
  refine ⟨fun w => ⟨canonical w,canonical_frobenius w,trace_symmetric p,canonical_normalized w⟩,?_⟩
  rintro ⟨c,frob,sym,norm⟩
  exact nondegenerate_of_normalized p frob sym norm

theorem canonical_dimension :
    η[A] ≫ (canonical h).counit = (p.dim A).asHom := trace_unit p

/-- The nonzero dimension condition makes both normalizing scalars invertible. -/
theorem special (k : Type*) [Field k] [Preadditive C] [Linear k C]
    (scalar : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ a : k, f = a • 𝟙 (𝟙_ C))
    (ne : (p.dim A).asHom ≠ 0) :
    (canonical h).comul ≫ μ[A] = 𝟙 A ∧ IsIso (η[A] ≫ (canonical h).counit) := by
  refine ⟨canonical_normalized h,?_⟩
  rw [canonical_dimension]
  obtain ⟨a,e⟩ := scalar (p.dim A).asHom
  have nz : a ≠ 0 := by rintro rfl; exact ne (e.trans (zero_smul ..))
  rw [e]
  exact ⟨a⁻¹ • 𝟙 _,by simp [smul_smul,nz],by simp [smul_smul,nz]⟩

end CatLib.FrobeniusPairing
