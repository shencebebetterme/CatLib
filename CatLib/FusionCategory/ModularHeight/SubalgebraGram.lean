/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:03:46 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.BranchGram
public import CatLib.FusionCategory.ModularHeight.SpinGram
public import CatLib.TensorCategory.Condensation.SequentialTensor
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence

/-! # The Gram relation after an intermediate condensation

Restricting a local module along an extension of connected étale algebras
agrees with the forgetful functor for the second stage of condensation.
The Gram relation for this second stage therefore controls the multiplicities
of the restricted modules, with the same vacuum label as the original one.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory FusionCenter LocalModules
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    (nd : IsMugerNondegenerate C) {r : RibbonStructure C} (hr : PositiveRibbon r)
    (T : C) [MonObj T] (hT : IsConnectedEtaleAlgebraObject ℂ T)

/-- State the restricted Gram relation before fixing the algebra structure
on the target of the extension. -/
private def RestrictGram (I : Type*) [Fintype I] (R : C) [MonObj R] (i : T ⟶ R) : Prop :=
  ∀ [IsMonHom i] (hR : IsConnectedEtaleAlgebraObject ℂ R),
    letI := braidedFusion ℂ R hR
    letI := RightModules.fusion ℂ T hT
    ∀ (e : I ≃ SimpleClass (LocalModules R)) (u : I), e u = fusionUnitClass ℂ →
    let Q := fun j => (RightModules.restrictScalars i).obj (e j).rep.obj
    ∃ S : Matrix I I ℂ, S * gram Q = gram Q * S ∧ ∀ j, S j u ≠ 0

section
variable [IsCommMonObj T] (B : CommMon (LocalModules T))
local notation "U" => Functor.obj (ambientAlgebra T) B

/-- Restricting the flattened action restores the original action of the
first algebra, by the unit law for the relative action. -/
private def restrictFlattenIso [IsMonHom (extensionMap T B).hom.hom] (M : LocalModules B.X) :
    M.obj.A.obj ≅ (RightModules.restrictScalars (extensionMap T B).hom.hom).obj ((flattenLocal T B).obj M).obj :=
  Monad.Algebra.isoMk (Iso.refl _) (by
    change 𝟙 _ ▷ _ ≫ _ = _ ≫ 𝟙 _
    rw [id_whiskerRight, Category.id_comp, Category.comp_id]
    exact flatten_restrict_action T B M.obj)

include nd hr in
private theorem flatten_gram (hB : IsConnectedEtaleAlgebraObject ℂ B.X)
    (I : Type*) [Fintype I] : RestrictGram T hT I (U).X (extensionMap T B).hom.hom := by
  intro hv hR
  let := braidedFusion ℂ T hT
  let := (braidedFusion ℂ T hT).rigid
  let := RightModules.rigid ℂ T hT.1.2
  let := RightModules.fusion ℂ T hT
  let := B.comm
  let := hR.1.1
  let := braidedFusion ℂ (U).X hR
  let := (braidedFusion ℂ (U).X hR).rigid
  let := braidedFusion ℂ B.X hB
  let := (braidedFusion ℂ B.X hB).rigid
  intro e u hu
  let L := sequentialEquivalence T B
  let q := SimpleClass.equivOfEquivalence L
  let z := e.trans q.symm
  have unit : z u = fusionUnitClass ℂ := by
    apply q.injective
    change q (q.symm (e u)) = _
    rw [Equiv.apply_symm_apply, hu]
    let a : (fusionUnitClass (C := LocalModules (U).X) ℂ).rep ≅
        (q (fusionUnitClass ℂ)).rep :=
      fusionUnitClassRepIso ℂ ≪≫ flattenUnitIso T B ≪≫
        L.functor.mapIso (fusionUnitClassRepIso ℂ).symm ≪≫
          (SimpleClass.mapRepIso L.functor (fusionUnitClass ℂ)).symm
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨a⟩
  let P := fun j => (z j).rep.obj.A
  let Q : I → RightModules T := fun j => (RightModules.restrictScalars (extensionMap T B).hom.hom).obj (e j).rep.obj
  let a (j : I) : (P j).obj ≅ Q j := by
    let k : L.functor.obj (z j).rep ≅ (e j).rep :=
      (SimpleClass.mapRepIso L.functor (z j)).symm ≪≫
        eqToIso (congrArg SimpleClass.rep (q.apply_symm_apply (e j)))
    exact restrictFlattenIso T B (z j).rep ≪≫
      (RightModules.restrictScalars (extensionMap T B).hom.hom).mapIso ((IsLocalModule (U).X).ι.mapIso k)
  have grams : gram P = gram Q := by
    ext i j
    let b : (P i ⟶ P j) ≃ₗ[ℂ] ((P i).obj ⟶ (P j).obj) := InducedCategory.homLinearEquiv
    exact congrArg (Nat.cast : ℕ → ℂ) (b.finrank_eq.trans (Linear.homCongr ℂ (a i) (a j)).finrank_eq)
  obtain ⟨S,comm,nz,_⟩ := exists_branchGram (LocalModules.nondegenerate ℂ T hT nd)
    B.X hB (LocalModules.positiveRibbon T hT hr) z u unit
  exact ⟨S,by rw [← grams]; exact comm,nz⟩

end

include nd hr in
/-- The Gram matrix obtained by restricting local simples along any morphism
of connected étale algebras commutes with a matrix of nonzero vacuum column. -/
theorem exists_restrictionGram {I : Type*} [Fintype I] (R : C) [MonObj R]
    (hR : IsConnectedEtaleAlgebraObject ℂ R) (i : T ⟶ R) [IsMonHom i]
    (e : I ≃ SimpleClass (LocalModules R)) (u : I) :
    letI := braidedFusion ℂ R hR
    letI := RightModules.fusion ℂ T hT
    e u = fusionUnitClass ℂ →
    let Q := fun j => (RightModules.restrictScalars i).obj (e j).rep.obj
    ∃ S : Matrix I I ℂ, S * gram Q = gram Q * S ∧ ∀ j, S j u ≠ 0 := by
  let := hT.1.1
  let := hR.1.1
  let B := fromExtension i
  have p := flatten_gram nd hr T hT B (fromExtension_connectedEtale ℂ T i hR) I
  have same : ((ambientAlgebra T).obj B).mon = (inferInstance : MonObj R) := by
    apply MonObj.ext
    exact (ambientAlgebra_mul T B).trans (extensionMul_fac i)
  have eq := congrArg (fun m : MonObj R => @RestrictGram _ _ _ T _ hT I _ R m i) same
  have h : RestrictGram T hT I R i := eq.mp p
  exact h hR e u

/-- The three-sector intermediate Gram hypothesis follows from positivity
and nondegeneracy of the ambient category. -/
theorem subalgebraGram (nd : IsMugerNondegenerate C) (R : C) [MonObj R]
    (hR : IsConnectedEtaleAlgebraObject ℂ R) {r : RibbonStructure C} (hr : PositiveRibbon r)
    (e : Fin 3 ≃ SimpleClass (LocalModules R)) :
    letI := braidedFusion ℂ R hR
    e 0 = fusionUnitClass ℂ → SubalgebraGram R (fun j => (e j).rep) := by
  intro hu T _ hT i _ _
  exact exists_restrictionGram nd hr T hT R hR i e 0 hu

end CatLib.ModularHeight
