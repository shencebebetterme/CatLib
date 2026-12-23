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

open scoped FiniteFunctions
include a in
theorem Equivariantization.aut_card (h : Equivariantization k F G) :
    Nat.card (Aut (Z)) = Nat.card G := by
  let n := h.normal k a
  let d := h.dominant k
  let t := kernelCharacterGroup k a b n d (trivial_crossing_of_swap k a b n (h.canSwap k))
  obtain ⟨e⟩ := h.functions k a n d
  exact Nat.card_congr ((t.toEquiv.trans (WithConv.equiv _)).trans
    ((e.arrowCongr (AlgEquiv.refl : k ≃ₐ[k] k)).trans
      ((WithConv.equiv _).symm.trans (FiniteFunctions.pointEquiv k G).symm.toEquiv)))

theorem Realized.acting_group (h : Realized k b (G := G)) (d : DominantBySubobjects F) :
    Nonempty (G ≃* Aut (Z)) := by
  let a := (leftFromRight b).2
  have q := equivariantization_of_realized k b d h
  have n := q.normal k a
  let t := (kernelEndGroup k a b n d).trans
    (kernelCharacterGroup k a b n d (trivial_crossing_of_swap k a b n (q.canSwap k))).symm
  obtain ⟨f,cent,ev,_⟩ := h
  let V := fun _ : G => 𝟙_ D
  let j := biproduct.lift (f := V) (fun g => F.map (actHom (A) f g) ≫ b.counit.app (𝟙_ D))
  have inj : Function.Injective f := by
    intro x y eq
    by_contra ne
    have w : j ≫ biproduct.π V x = j ≫ biproduct.π V y := by
      unfold j
      rw [biproduct.lift_π,biproduct.lift_π]
      unfold actHom
      rw [eq]
    let : IsIso j := ev
    have v := congrArg (biproduct.ι V x ≫ ·) ((cancel_epi j).mp w)
    rw [biproduct.ι_π_self,biproduct.ι_π_ne V ne] at v
    let : Simple (𝟙_ D) := RingCategory.simpleUnit k
    exact (id_nonzero (𝟙_ D)) v
  have m : Function.Injective (t.toMonoidHom.comp f) := t.injective.comp inj
  let : Finite (Aut (Z)) := Nat.finite_of_card_ne_zero (by
    rw [q.aut_card k a b]
    exact Nat.card_pos.ne')
  exact ⟨MulEquiv.ofBijective _ (m.bijective_of_nat_card_le (q.aut_card k a b).le)⟩

end CatLib.TensorFunctor
