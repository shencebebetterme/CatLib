/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:01:47 +08:00
-/
module

public import CatLib.FusionCategory.EtaleExtensions
public import CatLib.FusionCategory.Dimension.LagrangianExtension

/-! # Recognizing Lagrangian extensions after forgetting the base

An algebra L in C_A⁰ corresponds to an extension A → U(L). If Aut(B) acts
transitively on the algebra maps A → B, then the isomorphism class of B
in C determines the local algebra over A. This distinguishes ambient
extensions in the argument for Gai–Schäfer-Nameki–Warman, arXiv:2605.31602,
Corollary II.12.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  {A B : Mon C} [IsCommMonObj A.X] [IsCommMonObj B.X]
  (i : A ⟶ B)

/-- If all maps A → B belong to the Aut(B)-orbit of i, an ambient
isomorphism U(L) ≅ B induces an isomorphism L ≅ (B,i) of local algebras. -/
theorem iso_of_ambient_iso_of_transitive
    (transitive : ∀ u : A ⟶ B, ∃ a : B ≅ B, i ≫ a.hom = u)
    (L : CommMon (LocalModules A.X))
    (e : ((ambientAlgebra A.X).obj L).toMon ≅ B) :
    Nonempty (L.toMon ≅ (fromExtension i.hom).toMon) := by
  let u : A ⟶ ((ambientAlgebra A.X).obj L).toMon := (extensionMap A.X L).hom
  obtain ⟨a, ha⟩ := transitive (u ≫ e.hom)
  let D : Under (CommMon.mk A.X) :=
    Under.mk (CommMon.homMk (A := CommMon.mk A.X) (B := CommMon.mk B.X) i)
  let j : (ambientAlgebra A.X).obj L ≅ CommMon.mk B.X :=
    (CommMon.fullyFaithfulForget₂Mon C).preimageIso (e ≪≫ a.symm)
  have w : u ≫ (e ≪≫ a.symm).hom = i := by
    rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, ← ha, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  let d : (toExtensions A.X).obj L ≅ D :=
    Under.isoMk j (CommMon.hom_ext _ _ (congrArg Mon.Hom.hom w))
  let ℓ : L ≅ liftUnder D :=
    (toExtensionsFullyFaithful A.X).preimageIso (d ≪≫ (fromExtensionIso D).symm)
  exact ⟨(CommMon.forget₂Mon _).mapIso ℓ⟩

end

attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
  (A : C) [MonObj A] [IsCommMonObj A] (et : IsConnectedEtaleAlgebraObject k A)
  (nd : IsMugerNondegenerate C)

include nd in
/-- A local Lagrangian remains Lagrangian in C, since
FPdim_C(U L)² = FPdim_C(A)² FPdim(C_A⁰) = FPdim(C). -/
theorem ambientAlgebra_lagrangian (L : CommMon (LocalModules A)) :
    letI := braidedFusion k A et
    letI := (braidedFusion k A et).rigid
    IsLagrangianAlgebra k L.X → IsLagrangianAlgebra k ((ambientAlgebra A).obj L).X := by
  let := braidedFusion k A et
  let := (braidedFusion k A et).rigid
  intro lag
  refine ⟨(ambientAlgebra_connectedEtale_iff k A et.1.2 L).mpr lag.1, ?_⟩
  change fusionFPDim k L.X.obj.A ^ 2 = _
  rw [fpDim_carrier k A et L.X, mul_pow, lag.2, globalFPDim k A et nd,
    mul_div_cancel₀ _ (pow_ne_zero 2 (fpDim_pos_of_connectedEtale k et).ne')]

end CatLib.LocalModules
