/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:35:38 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Equivariant
public import CatLib.TensorCategory.ExactSequence.Centrality.SplitOrbit
public import CatLib.TensorCategory.ExactSequence.RightAdjoint

/-! # Recognition of equivariantization over the ground field -/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory Limits MonoidalCategory Category RelativeCenter GaloisAlgebra
open scoped Bimonad CentralMonObj
set_option backward.isDefEq.respectTransparency false
universe u v

section
variable (k : Type*) [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Monoidal] [F.Additive] [IsTensorFunctor k F] {R L : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)

omit [IsTensorFunctor k F] in
/-- Lemma 5.14. The half-braiding of the induced algebra becomes trivial
precisely when the two coactions of the Hopf monad agree. -/
theorem crossing_iff_cocommutative (n : IsNormalTensorFunctor F) :
    letI := a.leftAdjointOplaxMonoidal
    tensorKernel (push F) (rightObj b (𝟙_ (RelativeCenter F))) ↔
      Bimonad.Cocommutative a.toMonad := by
  let := a.leftAdjointOplaxMonoidal
  let := tensorCenter k (C := C)
  let := RelativeCenter.tensor (F := F) k
  let := (liftRight b).2.isLeftAdjoint
  exact (normal_push_iff k a b).symm.trans <| (IsNormalTensorFunctor.iff_left k
    (liftAdjunction a).2).trans <| (trivial_iff k
      (P := (push F).obj (adjointObj a (𝟙_ (RelativeCenter F))))
      (n.trivial_left k a)).trans (cocommutative_iff_projections a).symm

theorem realized_of_crossing {G : Type} [Group G] [Finite G]
    (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F)
    (c : tensorKernel (push F) (rightObj b (𝟙_ (RelativeCenter F))))
    (r : KernelOrbit k F G) : Realized k b (G := G) := by
  let t := r.action b n
  let : IsCentralAction (inducedUnitAlgebra b) t := by
    constructor
    intro g X
    obtain ⟨f,e⟩ := kernel_full k c c (actHom (inducedUnitAlgebra b) t g)
    rw [← e]
    exact f.comm X
  exact ⟨t,inferInstance,r.evaluations_iso b n,r.galois b n,descent_of_galois k b t d⟩

end
variable (k : Type u) [Field k] {C : Type (u+1)} {D : Type*} [Category.{u} C] [Category.{u} D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Monoidal] [F.Additive] [IsTensorFunctor k F] {R L : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)
    (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F)

/-- Recognition with the induced commutative algebra written as a finite
product of copies of the ground field. The descent action is on modules
over the original induced central algebra. -/
theorem realized_of_split (c : tensorKernel (push F) (rightObj b (𝟙_ (RelativeCenter F))))
    {I : Type*} (e : (kernelHopf k a n d).val ≃ₐ[k] (I → k)) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), Realized k b (G := G) := by
  classical
  obtain ⟨H,gr,fin,⟨r⟩⟩ := KernelOrbit.of_characters k a n d (by
    intro z h
    apply e.injective
    rw [map_zero]
    funext i
    exact h ((Pi.evalAlgHom k (fun _ : I => k) i).comp e.toAlgHom))
  let := Fintype.ofFinite H
  let := Fintype.ofEquiv H (equivShrink.{0} H)
  exact ⟨Shrink.{0} H,inferInstance,inferInstance,realized_of_crossing k b n d c
    (r.reindex Shrink.mulEquiv.symm)⟩

theorem equivariantization_of_split {I : Type*}
    (e : (kernelHopf k a n d).val ≃ₐ[k] (I → k)) :
    letI := a.leftAdjointOplaxMonoidal
    Bimonad.Cocommutative a.toMonad →
      ∃ (G : Type) (_ : Group G) (_ : Fintype G), Equivariantization k F G := by
  let := a.leftAdjointOplaxMonoidal
  intro c
  let r := (rightFromLeft a).2
  obtain ⟨G,gr,fin,h⟩ := realized_of_split k a r n d
    ((crossing_iff_cocommutative k a r n).mpr c) e
  exact ⟨G,gr,fin,equivariantization_of_realized k r d h⟩

end CatLib.TensorFunctor
