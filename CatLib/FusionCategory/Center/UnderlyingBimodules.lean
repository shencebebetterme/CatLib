module

public import CatLib.FusionCategory.Center.UnderlyingModules
public import CatLib.TensorCategory.Module.BimoduleBaseChange
public import CatLib.TensorCategory.Module.BimoduleComposition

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

namespace RightModules
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] (L : Mon C) [IsCommMonObj L.X]

/-- The lift to bimodules for the negative crossing uses the left action `r ∘ c⁻¹_{M,L}`. -/
def negativeBimoduleLift : RightModules L.X ⥤ Bimod L L := by
  let c := commutative_reverse L.X
  letI := reverseBraiding C
  letI := c
  exact toBraidedBimod L

/-- For the tensor `⊗₋`, the negative bimodule lift preserves the relative product. -/
@[instance_reducible] def negativeBimoduleLiftMonoidal [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)] :
    letI := negativeMonoidal L.X
    (negativeBimoduleLift L).Monoidal := by
  let c := commutative_reverse L.X
  letI := reverseBraiding C
  letI := c
  exact toBraidedBimodMonoidal L
end RightModules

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

end FusionCenter
end CatLib
