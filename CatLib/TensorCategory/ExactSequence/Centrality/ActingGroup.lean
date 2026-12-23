/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:53:59 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.CentralAutomorphisms
public import CatLib.TensorCategory.ExactSequence.Centrality.EquivariantCriterion

/-! # Recovering the acting group from the induced central algebra -/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory Limits MonoidalCategory RelativeCenter GaloisAlgebra
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable (k : Type u) [Field k] {C : Type (u+1)} {D : Type*} [Category.{u} C] [Category.{u} D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Monoidal] [F.Additive] [IsTensorFunctor k F] {R L : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)
    {G : Type} [Group G] [Finite G]
local notation "Z" => inducedUnitAlgebra (Sigma.snd (liftRight b))
local notation "A" => inducedUnitAlgebra b

/-- The dual group of the kernel coend without a chosen presentation of
the exact sequence. -/
def kernelCharacterGroup (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F)
    (c : tensorKernel (push F) (rightObj b (𝟙_ (RelativeCenter F)))) :
    Aut (Z) ≃* WithConv ((kernelHopf k a n d).val →ₐ[k] k) := by
  let := (kernel k F).isMonoidal
  let := (kernel k F).tensorCategory k
  let := finite_kernel k a n d
  let : FiniteTensorCategory k (tensorKernel F).FullSubcategory := { }
  let := (kernel k F).tensor_inclusion k
  exact (TensorExactSequence.of_kernel n d).centralGroup k a b c

def kernelEndGroup (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F) :
    End (A) ≃* WithConv ((kernelHopf k a n d).val →ₐ[k] k) := by
  let := (kernel k F).isMonoidal
  let := (kernel k F).tensorCategory k
  let := finite_kernel k a n d
  let : FiniteTensorCategory k (tensorKernel F).FullSubcategory := { }
  let := (kernel k F).tensor_inclusion k
  exact (TensorExactSequence.of_kernel n d).endGroup k a b

include a in
/-- The acting group is recovered as a group for any comparison square,
including in the modular characteristic case. -/
theorem Equivariantization.acting_group (h : Equivariantization k F G) :
    Nonempty (G ≃* Aut (Z)) := by
  let n := h.normal k a
  let d := h.dominant k
  let t := kernelCharacterGroup k a b n d (trivial_crossing_of_swap k a b n (h.canSwap k))
  obtain ⟨e⟩ := h.coordinates k a n d
  exact ⟨(FiniteFunctions.recover e).trans t.symm⟩

include a in
theorem Equivariantization.aut_card (h : Equivariantization k F G) :
    Nat.card (Aut (Z)) = Nat.card G :=
  Nat.card_congr (h.acting_group k a b).some.symm.toEquiv

theorem Realized.acting_group (h : Realized k b (G := G)) (d : DominantBySubobjects F) :
    Nonempty (G ≃* Aut (Z)) :=
  (equivariantization_of_realized k b d h).acting_group k (leftFromRight b).2 b

end CatLib.TensorFunctor
