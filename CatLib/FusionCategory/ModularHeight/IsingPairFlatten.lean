/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:21:03 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.IsingPairMetric
public import CatLib.FusionCategory.Witt.GluingBoth

/-! # Flattening the two condensations of the Ising pair -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits FusionCenter LocalModules
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {C D : Type*} [Category* C] [Category* D] [BraidedFusionCategory ℂ C]
    [BraidedFusionCategory ℂ D]

theorem self_iso {V W : C} (e : V ≅ W) {a : ℂ} (h : (β_ W W).hom = a • 𝟙 _) :
    (β_ V V).hom = a • 𝟙 _ := by
  apply (cancel_mono (e.hom ⊗ₘ e.hom)).mp
  rw [← BraidedCategory.braiding_naturality, h, Linear.comp_smul, Linear.smul_comp,
    Category.id_comp, Category.comp_id]

theorem self_map (E : LinearBraidedEquivalence ℂ C D) {V : C} {a : ℂ}
    (h : (β_ V V).hom = a • 𝟙 _) :
    (β_ (E.equiv.functor.obj V) (E.equiv.functor.obj V)).hom = a • 𝟙 _ := by
  let F := E.equiv.functor
  apply (cancel_mono (Functor.LaxMonoidal.μ F V V)).mp
  erw [← Functor.LaxBraided.braided, h, F.map_smul, F.map_id,
    Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]

end

/-- Four specified underlying rows in a single ambient category, together
with the metric identification of its local module category. -/
structure IsingRows (Z : Witt.Model ℂ) (W : Fin 4 → Z.C) where
  H : Mon Z.C
  hH : IsConnectedEtaleAlgebraObject ℂ H.X
  e : Fin 4 ≃ SimpleClass (LocalModules H.X)
  rows : ∀ i, Nonempty ((e i).rep.obj.A ≅ W i)
  crossing :
    letI := braidedFusion ℂ H.X hH
    ∀ i, (β_ (e i).rep (e i).rep).hom = fourTwist i • 𝟙 _
  equivalent : ReverseCyclic (Z.condense H.X hH)

variable {X Y Z : Witt.Model ℂ}

theorem ReverseCyclic.transport (h : ReverseCyclic X) (E : LinearBraidedEquivalence ℂ X.C Y.C) :
    ReverseCyclic Y := by
  let F := E.symm.reverse
  let := reverseBraiding X.C
  let := reverseBraiding Y.C
  exact h.map (fun e => F.trans e)

def PairData.flatten (B : Z.C) [MonObj B] (hB : IsConnectedEtaleAlgebraObject ℂ B)
    (P : PairData (Z.condense B hB)) (W : Fin 4 → Z.C)
    (rows : ∀ i, Nonempty ((P.rows i).obj.A ≅ W i)) : IsingRows Z W := by
  letI := hB.1.1
  letI := braidedFusion ℂ B hB
  letI := (braidedFusion ℂ B hB).rigid
  letI := P.algebra
  letI := P.commutative
  let T : CommMon (LocalModules B) := CommMon.mk P.A
  let U := (ambientAlgebra B).obj T
  have hU : IsConnectedEtaleAlgebraObject ℂ U.X :=
    (ambientAlgebra_connectedEtale_iff ℂ B hB.1.2 T).mpr P.connected
  letI := U.comm
  letI := braidedFusion ℂ U.X hU
  letI := braidedFusion ℂ T.X P.connected
  let E := Witt.Product.flattenLinear (Z := Z) B hB T P.connected
  let e := P.labels.2.choose
  refine ⟨U.toMon, hU, e.trans (SimpleClass.equivOfEquivalence E.equiv), ?_, ?_,
    ReverseCyclic.transport (X := P.Q) (Y := Z.condense U.X hU) P.equivalent E⟩
  · intro i
    let a := SimpleClass.mapRepIso E.equiv.functor (e i)
    let b := P.labels.2.choose_spec.1 i
    exact ⟨(forget U.X).mapIso a ≪≫ (forget B).mapIso b.some ≪≫ (rows i).some⟩
  · intro i
    let := (braidedFusion ℂ T.X P.connected).rigid
    let j := e i
    have ht : twistScalar ℂ P.localRibbon j = fourTwist i :=
      smul_left_injective ℂ (id_nonzero j.rep)
        ((twistScalar_smul_id ℂ P.localRibbon j).trans (P.labels.2.choose_spec.2 i))
    have h := P.local_positive.self_braiding_eq_twist j
      (fusionFPDim_rep_of_invertible ℂ j (P.labels.1 _ inferInstance))
    rw [ht] at h
    exact self_iso (SimpleClass.mapRepIso E.equiv.functor j) (self_map E h)

end CatLib.ModularHeight
