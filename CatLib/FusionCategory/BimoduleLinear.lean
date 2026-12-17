/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:18:53 +08:00
-/
module

public import CatLib.FusionCategory.BimoduleFusion
public import CatLib.FusionCategory.ModuleIndecomposable

/-! # Scalars on the carriers of bimodules

The fusion structure on endobimodules is transported from module
endofunctors. Evaluating at the regular module identifies the transported
scalar action with the original one on carrier morphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite tensorByBimodule ModuleFunctor
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    (A : Mon C) [Nonempty (SimpleClass (RightModules A.X))]
    (sep : IsSeparableAlgebraObject A.X)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := RightModules A.X))

local notation "Dual" => DualModuleCategory C (RightModules A.X) k

/-- The ordinary forgetful functor on bimodules respects the scalar
multiplication transported along the Eilenberg–Watts equivalence. -/
theorem bimoduleForgetLinear :
    letI := bimoduleFusion k A sep irr
    (Bimod.forget A (B := A)).Linear k := by
  let := DualModuleCategory.algebraModuleFusion k A sep irr
  let := FusionCategory.reverseTensor (C := Dual) (k := k)
  let e := bimoduleDualReverseEquivalence k A
  let := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
  let := e.fullyFaithfulFunctor.additive_ofFullyFaithful
  let := linearOfFullyFaithful k e.functor e.fullyFaithfulFunctor
  let := linearFunctor_ofFullyFaithful k e.functor e.fullyFaithfulFunctor
  let := bimoduleFusion k A sep irr
  constructor
  intro P Q f r
  let R := RightModules.regular A.X
  have h : (mapApp (r • f) R).f = r • (mapApp f R).f :=
    congrArg (fun t : e.functor.obj P ⟶ e.functor.obj Q => (t.unmop.unmop.hom.hom.app R).f)
      (e.functor.map_smul r f)
  have natural (b : P ⟶ Q) : (mapApp b R).f ≫ (evaluateTensorIso Q).hom.hom =
      (evaluateTensorIso P).hom.hom ≫ b.hom := by
    apply (cancel_epi (π P R)).mp
    rw [π_mapApp_assoc, π_evaluateTensorIso, π_evaluateTensorIso_assoc]
    exact b.left_act_hom.symm
  change (r • f).hom = r • f.hom
  have : Epi (evaluateTensorIso P).hom.hom :=
    inferInstanceAs (Epi ((Bimod.forget A (B := A)).mapIso (evaluateTensorIso P)).hom)
  apply (cancel_epi (evaluateTensorIso P).hom.hom).mp
  rw [← natural, h, Linear.smul_comp, natural, Linear.comp_smul]

/-- The category of endobimodules for a connected separable algebra is
fusion. No braiding or commutativity is required. -/
@[instance_reducible] def connectedBimoduleFusion
    (L : Mon C) (s : IsSeparableAlgebraObject L.X)
    (d : Module.finrank k (𝟙_ C ⟶ L.X) = 1) : FusionCategory k (Bimod L L) := by
  have := RightModules.simple_regular_of_finrank_one k L.X
    (RightModules.semisimple_of_fusion k s _) d
  have : Nonempty (SimpleClass (RightModules L.X)) := ⟨SimpleClass.of (RightModules.regular L.X)⟩
  exact bimoduleFusion k L s (RightModules.indecomposable_of_separable_of_finrank_one k L.X s d)

end CatLib
