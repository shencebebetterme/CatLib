/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:33:30 +08:00
-/
module

public import CatLib.FusionCategory.Center.RibbonGenerators
public import CatLib.FusionCategory.Center.InductionProjectionFormula

/-! # Twist-weighted monodromy traces on central induction

The simple expansion uses the multiplicity of each underlying central
simple in the inducing object. Dualizing the external color gives the
adjoint of the normalized positive Hopf-link matrix.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidedCategory Limits Matrix
open scoped MonoidalCategory ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section Ribbon
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [BraidedCategory C]
  [Fintype (SimpleClass C)] (r : RibbonStructure C)

/-- Decompose a ribbon trace after applying an additive endofunctor,
with an arbitrary natural endomorphism on its image. -/
theorem ribbonTrace_functor_sum_simples (F : C ⥤ C) [F.Additive] (a : F ⟶ F) (Y : C) :
    ribbonTrace ℂ r (F.obj Y) (a.app Y) = ∑ i : SimpleClass C,
      (Module.finrank ℂ (i.rep ⟶ Y) : ℂ) * ribbonTrace ℂ r (F.obj i.rep) (a.app i.rep) := by
  obtain ⟨n,B,hB,⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := ℂ) Y
  let (j : Fin n) : Simple (B j) := hB j
  let inc (j : Fin n) := biproduct.ι B j ≫ e.inv
  let pr (j : Fin n) := e.hom ≫ biproduct.π B j
  have split (j) : inc j ≫ pr j = 𝟙 _ := by simp [inc,pr]
  have total : ∑ j, pr j ≫ inc j = 𝟙 Y := by
    simp only [inc,pr,Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π B _)]; rw [← Preadditive.sum_comp,biproduct.total]; simp
  have decomp : a.app Y = ∑ j, (F.map (pr j) ≫ F.map (inc j)) ≫ a.app Y := by
    rw [←Preadditive.sum_comp]; simp only [←F.map_comp,←F.map_sum,total,F.map_id,Category.id_comp]
  rw [← sum_simple_weights ℂ e (fun i => ribbonTrace ℂ r (F.obj i.rep) (a.app i.rep)),decomp,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Category.assoc]
  have cyc := r.trace_cyclic (F.map (pr j)) (F.map (inc j) ≫ a.app Y)
  have reduced : (F.map (inc j) ≫ a.app Y) ≫ F.map (pr j) = a.app (B j) := by
    rw [a.naturality, Category.assoc, ←F.map_comp,split,F.map_id,Category.comp_id]
  rw [reduced] at cyc
  let v := F.mapIso (SimpleClass.repOfIso (B j))
  have eq : v.inv ≫ a.app (SimpleClass.of (B j)).rep ≫ v.hom = a.app (B j) := by
    change F.map _ ≫ a.app _ ≫ F.map _ = _
    rw [←a.naturality,←Category.assoc,←F.map_comp,Iso.inv_hom_id,F.map_id,Category.id_comp]
  exact congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
    (cyc.trans (eq ▸ r.trace_conjugate v (a.app _)))

/-- Apply the twist on the moving strand, then take it once around the external color. -/
def twistMonodromy (A : C) (m : ℕ) : tensorLeft A ⟶ tensorLeft A where
  app Y := A ◁ ((End.of r.θ.hom ^ m).asHom.app Y) ≫ (doubleBraiding A Y).hom
  naturality {X Y} f := by
    change A ◁ f ≫ A ◁ _ ≫ _ = (A ◁ _ ≫ _) ≫ A ◁ f
    have hn : f ≫ _ = _ ≫ f := ((End.of r.θ.hom ^ m).asHom).naturality f
    rw [←Category.assoc,←whiskerLeft_comp,hn,
      whiskerLeft_comp,Category.assoc,Category.assoc]
    simp [doubleBraiding]

/-- The spectral expansion of the twisted Hopf link. -/
theorem ribbonTrace_twistMonodromy (A Y : C) (m : ℕ) :
    ribbonTrace ℂ r (A ⊗ Y) ((twistMonodromy r A m).app Y) =
      ∑ i : SimpleClass C, (Module.finrank ℂ (i.rep ⟶ Y) : ℂ) *
        (twistScalar ℂ r i)^m * hopfTrace r A i.rep := by
  refine (ribbonTrace_functor_sum_simples r (tensorLeft A) (twistMonodromy r A m) Y).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have component : ((End.of r.θ.hom ^ m).asHom).app i.rep =
      (End.of (r.θ.hom.app i.rep) ^ m).asHom := by induction m <;> simp_all [pow_succ]
  change _ * ribbonTrace ℂ r _ ((A ◁ _) ≫ (doubleBraiding A i.rep).hom) = _
  rw [component,←twistScalar_smul_id ℂ r i]
  change _ * ribbonTrace ℂ r _ ((A ◁ (((twistScalar ℂ r i • (1 : End i.rep)) ^ m).asHom)) ≫ _) = _
  rw [smul_pow,one_pow]
  change _ * ribbonTrace ℂ r _ ((A ◁ (_ • 𝟙 i.rep)) ≫ _) = _
  rw [MonoidalLinear.whiskerLeft_smul,whiskerLeft_id,Linear.smul_comp,Category.id_comp,map_smul,smul_eq_mul,mul_assoc]
  rfl

end Ribbon
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
local notation "L" => SimpleClass (Center C)
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2

include hs in
/-- At the dual external label, the normalized trace on central induction is
the adjoint Hopf matrix applied to the twist-weighted restriction multiplicities. -/
theorem induction_twistMonodromy_eq_adjointS (i : L) (V : C) (m : ℕ) :
    let A := (fusionDualClass ℂ i).rep
    let Y := centralInductionObj ℂ V
    ribbonTrace ℂ r (A ⊗ Y) ((twistMonodromy r A m).app Y) / D =
      ((centerNormalizedS p r)ᴴ *ᵥ fun b : L =>
        twistScalar ℂ r b ^ m * (Module.finrank ℂ (b.rep.1 ⟶ V) : ℂ)) i := by
  intro A Y
  rw [ribbonTrace_twistMonodromy,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have adj : Module.finrank ℂ (j.rep ⟶ Y) = Module.finrank ℂ (j.rep.1 ⟶ V) :=
    (adjointHomLinearEquiv ℂ (inductionAdjunction (C := C) ℂ).2 j.rep V).finrank_eq
  rw [show hopfTrace r A j.rep = r.sMatrix ℂ (fusionDualClass ℂ i) j from
    (r.sMatrix_apply ℂ (fusionDualClass ℂ i) j).symm]
  change _ * _ * r.sMatrix ℂ (fusionDualClass ℂ i) j / D =
    conj (r.sMatrix ℂ j i / D) * _
  rw [adj,sMatrix_dual_left,sMatrix_swap r j i,map_div₀]
  have realD : conj D = D := by simp only [map_sum,map_pow,sphericalDimension_real p hs]
  rw [realD]
  ring

end CatLib.FusionCenter
