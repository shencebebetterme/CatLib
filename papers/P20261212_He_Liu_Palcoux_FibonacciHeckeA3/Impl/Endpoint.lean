/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.MinimumAlgebra
public import CatLib.TensorCategory.Module.RegularDeligneAction
public import CatLib.TensorCategory.Module.CanonicalAlgebraDeligne
public import CatLib.TensorCategory.Module.SeparableFunctor
public import CatLib.CategoryTheory.Monoidal.Duality.DualPairings

/-! # The regular bimodule of the endpoint parabolic

Starting with the tensor functor from the enveloping category of a rank-two
fusion category, construct the separable algebra of the endpoint row. Its
underlying object is the image of the two diagonal summands in the regular
bimodule algebra. This gives the existence direction at rank twelve in
Proposition 6.2.
-/

@[expose] public section
noncomputable section

namespace CatLib.MoritaClassification.Actions
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open ModuleInternalHom CanonicalAlgebra InternalHochschild Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts FusionCategory.reverseTensor
  FiniteAbelianCategory.finite_simples Fintype.ofFinite
attribute [local instance 2000] RightRigidCategory.rightDual
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory ℂ D] [FusionCategory ℂ E]
    (P : DeligneTensorProduct.{0,1} ℂ D Dᴹᵒᵖ E) [P.tensor.obj.Monoidal]

/-- The regular bimodule gives a separable algebra on the diagonal sum. -/
theorem regular_bimodule_algebra :
    ∃ A : Mon E, IsSeparableAlgebraObject A.X ∧
      Nonempty (A.X ≅ ⨁ fun i : SimpleClass D =>
        P.tensor.obj.obj ((i.repᘁ : D), mop i.rep)) := by
  let := deligneAction P
  let := deligneLinearModule P
  let t := deligneRegularEnvelopingAction P
  let h (x : D) := fusionWitness (C := E) ℂ (𝟙_ D) x
  let l (X : D) : P.tensor.obj.obj (X, 𝟙_ Dᴹᵒᵖ) ⊙ₗ (𝟙_ D) ≅ X :=
    t.iso (X, 𝟙_ Dᴹᵒᵖ) (𝟙_ D) ≪≫ ρ_ (X ⊗ 𝟙_ D) ≪≫ ρ_ X
  let r (X : D) : P.tensor.obj.obj (𝟙_ D, mop X) ⊙ₗ (𝟙_ D) ≅ X :=
    t.iso (𝟙_ D, mop X) (𝟙_ D) ≪≫ (tensorRight X).mapIso (λ_ (𝟙_ D)) ≪≫ λ_ X
  let d := exteriorDecomposition ℂ P (mopEquiv D) (h (𝟙_ D)) l r
  refine ⟨endAlgebra (h (𝟙_ D)), separable_endAlgebra ℂ h
    (IsMultifusionCategory.semisimple (k := ℂ)), ⟨d ≪≫ biproduct.mapIso ?_⟩⟩
  intro i
  exact μIso P.tensor.obj ((i.repᘁ : D), 𝟙_ Dᴹᵒᵖ) (𝟙_ D, mop i.rep) ≪≫
    P.tensor.obj.mapIso ((ρ_ (i.repᘁ : D)).prod (λ_ (mop i.rep)))

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

private theorem pair_sum (W : Fin 2 → C)
    (X Y : C) (x : W 0 ≅ X) (y : W 1 ≅ Y) :
    Nonempty ((⨁ W) ≅ X ⊞ Y) := by
  refine ⟨(IsMultifusionCategory.semisimple (k := ℂ) (⨁ W)).isoOfHomDimensions ℂ
    (IsMultifusionCategory.semisimple (k := ℂ) (X ⊞ Y)) ?_⟩
  intro i
  have add := (homToBiconeEquiv ℂ (BinaryBiproduct.bicone X Y)
    biprod.total i.rep).finrank_eq.trans (Module.finrank_prod ..)
  rw [(homBiproductLinearEquiv ℂ i.rep W).finrank_eq, Module.finrank_pi_fintype,
    Fin.sum_univ_two, add, (Linear.homCongr ℂ (Iso.refl i.rep) x).finrank_eq,
    (Linear.homCongr ℂ (Iso.refl i.rep) y).finrank_eq]

variable (e : Fin 24 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass ℂ)
    (sd : ∀ c, ((e (generator c)).rep)ᘁ ≅ (e (generator c)).rep)
    (fusion : ∀ v c j, categoryTable ℂ e v (generator c) j = rank24.N c v j)

include unit sd fusion in
/-- Proposition 6.2 at rank twelve, from the given endpoint parabolic.
The endpoint tensor functor sends the nontrivial diagonal pair to `[13]`. -/
theorem hasLift_twelve (F : E ⥤ C) [F.Monoidal] [F.Additive]
    (l : Fin 2 ≃ SimpleClass D) (first : l 0 = fusionUnitClass ℂ)
    (endpoint : F.obj (P.tensor.obj.obj (((l 1).repᘁ : D), mop (l 1).rep)) ≅ (e 5).rep) :
    Model.r12.HasLift e := by
  obtain ⟨A, sep, ⟨d⟩⟩ := regular_bimodule_algebra P
  let W (i : SimpleClass D) := P.tensor.obj.obj ((i.repᘁ : D), mop i.rep)
  let u : (l 0).rep ≅ 𝟙_ D :=
    eqToIso (congrArg SimpleClass.rep first) ≪≫ fusionUnitClassRepIso ℂ
  let v : W (l 0) ≅ 𝟙_ E :=
    P.tensor.obj.mapIso ((dualIso u.symm ≪≫ FusionCenter.unitRightDual).prod
      ((mopFunctor D).mapIso u)) ≪≫ (εIso P.tensor.obj).symm
  let w : F.obj (W (l 0)) ≅ 𝟙_ C := F.mapIso v ≪≫ (εIso F).symm
  let t := biproduct.whiskerEquiv (g := W) (f := W ∘ l) l (fun _ => Iso.refl _)
  obtain ⟨b⟩ := pair_sum (F.obj ∘ (W ∘ l)) (𝟙_ C) (e 5).rep w endpoint
  exact (hasLift_twelve_iff e unit sd fusion).mpr
    ⟨F.mapMon.obj A, sep.map F A.X, ⟨F.mapIso (d ≪≫ t.symm) ≪≫ F.mapBiproduct (W ∘ l) ≪≫ b⟩⟩

end CatLib.MoritaClassification.Actions
