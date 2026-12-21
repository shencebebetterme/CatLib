/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 09:48:31 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.OppositeEndpoint
public import CatLib.TensorCategory.Factorization.RegularCancellation

/-! # Cancellation for the regular dual of a tensor reverse -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped Classical
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
universe v
attribute [local instance] Abelian.hasFiniteBiproducts FiniteTensorCategory.reverseTensor

open RelativeSequence FiniteTensorCategory
attribute [local instance] regularLinearModuleCategory
variable (k : Type v) [Field k] (C : Type*) [Category.{v} C] [FiniteTensorCategory k C]

set_option quotPrecheck false
local notation "V" => ModuleFunctor.regularDualEquivalence k Cᴹᵒᵖ
local notation "D" => DualModel.oppositeEndpoint k C

/-- The first-factor identification determined by the regular dual of
the reversed category is monoidally isomorphic to the identity. -/
theorem firstFactor_identity :
    MonoidallyIsomorphic (firstFactor (D)) (𝟭 Cᴹᵒᵖ) := by
  let H := (mopMopEquivalence C).inverse
  let : H.Monoidal := inferInstanceAs (mopMopEquivalence C).inverse.Monoidal
  let : (V).inverse.Monoidal := (V).inverseMonoidal
  let : (V).unitIso.inv.IsMonoidal := inferInstanceAs (V).unitIso.inv.IsMonoidal
  let z := Functor.associator H (V).functor (V).inverse ≪≫
    Functor.isoWhiskerLeft H (V).unitIso.symm ≪≫ H.rightUnitor
  have h : z.hom.IsMonoidal := by
    simp only [z,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerLeft_hom]
    infer_instance
  let e : firstFactor (D) ≅ 𝟭 Cᴹᵒᵖ :=
    NatIso.ofComponents (fun c => (z.app c.unmop).unmop)
      (fun f => congrArg Quiver.Hom.unmop (z.hom.naturality f.unmop))
  refine ⟨e,?_⟩
  constructor
  · exact congrArg Quiver.Hom.unmop h.unit
  · intro c d
    exact congrArg Quiver.Hom.unmop (h.tensor d.unmop c.unmop)

open MonoidallyIsomorphic
local notation "W" => ModuleFunctor.regularDualEquivalence k C

/-- In these regular coordinates the second embedding acts by the
actual right translations, without reindexing the factors. -/
theorem regular_square {E U Y : Type*} [Category* E] [Category* U] [Category* Y]
    [MonoidalCategory E] [MonoidalCategory U] [MonoidalCategory Y]
    (j : Cᴹᵒᵖ ⥤ E) (b : E ⥤ Y) (f : Cᴹᵒᵖ ⥤ U) (g : U ⥤ Y)
    [j.Monoidal] [b.Monoidal] [f.Monoidal] [g.Monoidal] :
    letI := (partner (D)).monoidal
    letI : (W).inverse.Monoidal := (W).inverseMonoidal
    MonoidallyIsomorphic (j ⋙ b)
      (((partner (D)).equiv.functor ⋙ (W).inverse ⋙ f) ⋙ g) ↔
    MonoidallyIsomorphic (j ⋙ b) (f ⋙ g) := by
  let := (partner (D)).monoidal
  let : (W).inverse.Monoidal := (W).inverseMonoidal
  have p : MonoidallyIsomorphic ((firstFactor (D) ⋙ j) ⋙ b) (j ⋙ b) :=
    (((firstFactor_identity k C).whiskerRight j).trans
      ⟨j.leftUnitor,inferInstanceAs j.leftUnitor.hom.IsMonoidal⟩).whiskerRight b
  exact (partner_square (D) j b f g).trans ⟨p.symm.trans, p.trans⟩

end CatLib.FiniteFactorization
