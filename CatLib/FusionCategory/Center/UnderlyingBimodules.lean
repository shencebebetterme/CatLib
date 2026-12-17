/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 09:09:52 +08:00
-/
module

public import CatLib.FusionCategory.Center.UnderlyingModules
public import CatLib.FusionCategory.Center.LagrangianTransport
public import CatLib.TensorCategory.Condensation.CentralBimodules

/-! # The bimodule comparison associated to an equivalence of centers

For `E : Z(B) ≃ᵇʳ Z(C)` put `L = E(I_B(𝟙))` and `A = U(L)`. An object
`Y ∈ B` gives the `(A,A)`-bimodule with carrier `U(E(I_B(Y)))`. Its
left action is obtained from its right action using the inverse crossing.
The resulting functor `B → {}_A C_A` preserves the balanced tensor product.
See EGNO, *Tensor Categories*, proof of Theorem 8.12.3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false

namespace FusionCenter
variable {k : Type*} [Field k] [IsAlgClosed k] {B C : Type*} [Category* B] [Category* C]
  [FusionCategory k B] [FusionCategory k C] (E : LinearBraidedEquivalence k (Center B) (Center C))
attribute [local instance] centerRigid
local notation "L" => transportedAlgebra E
local notation "A" => Functor.obj (Functor.mapMon (Center.forget C)) (L)
local instance : IsCommMonObj (L).X := (E.equiv.functor.mapCommMon.obj (CommMon.mk (canonicalAlgebra k B).X)).comm

/-- The comparison to bimodules `B → {}_A C_A` acts on objects by `Y ↦ U E I_B(Y)`. -/
def transportedBimoduleFunctor : B ⥤ Bimod (A) (A) :=
  (transportedAlgebraModules E).functor ⋙ RightModules.negativeBimoduleLift (L) ⋙ Bimodule.map (Center.forget C) (L) (L)

instance transportedBimoduleFunctorMonoidal : (transportedBimoduleFunctor E).Monoidal := by
  letI := RightModules.negativeMonoidal (L).X
  letI := transportedAlgebraModulesMonoidal E
  letI := RightModules.negativeBimoduleLiftMonoidal (L)
  letI : (Center.forget C).IsLeftAdjoint := ⟨_, ⟨FusionCategory.centralInductionAdjunction k C⟩⟩
  unfold transportedBimoduleFunctor
  infer_instance

/-- On the full category `C_A`, the right action of `Y ∈ B` is the equivariant
endofunctor `m ↦ m ⊗_A U E I_B(Y)`. Its product is composition in diagrammatic order. -/
def transportedModuleAction : B ⥤ RightExactModuleFunctor C (RightModules (A).X) (RightModules (A).X) k :=
  transportedBimoduleFunctor E ⋙ tensorByBimodule.exactRepresentation k (A) (A)

instance : (transportedModuleAction E).Monoidal := by unfold transportedModuleAction; infer_instance

open tensorByBimodule
instance : (transportedModuleAction E).Additive where
  map_add {X Y f g} := by
    let H := transportedBimoduleFunctor E
    let K := (transportedAlgebraModules E).functor
    let : K.Additive := Functor.additive_of_preserves_binary_products _
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    apply (cancel_epi (π (H.obj X) m)).mp
    change π _ m ≫ (mapApp (H.map (f + g)) m).f =
      π _ m ≫ ((mapApp (H.map f) m).f + (mapApp (H.map g) m).f)
    rw [Preadditive.comp_add, π_mapApp, π_mapApp, π_mapApp]
    change m.A ◁ (K.map (f + g)).f.f ≫ _ = m.A ◁ (K.map f).f.f ≫ _ + m.A ◁ (K.map g).f.f ≫ _
    rw [K.map_add]
    change m.A ◁ ((K.map f).f.f + (K.map g).f.f) ≫ _ = _
    simp

instance : (transportedModuleAction E).Linear k where
  map_smul {X Y} f r := by
    let H := transportedBimoduleFunctor E
    let K := (transportedAlgebraModules E).functor
    let : K.Linear k := transportedAlgebraModules_linear E
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    apply (cancel_epi (π (H.obj X) m)).mp
    change π _ m ≫ (mapApp (H.map (r • f)) m).f = π _ m ≫ (r • (mapApp (H.map f) m).f)
    rw [Linear.comp_smul, π_mapApp, π_mapApp]
    change m.A ◁ (K.map (r • f)).f.f ≫ _ = r • (m.A ◁ (K.map f).f.f ≫ _)
    rw [K.map_smul]
    change m.A ◁ (r • (K.map f).f.f) ≫ _ = _
    simp

end FusionCenter
end CatLib
