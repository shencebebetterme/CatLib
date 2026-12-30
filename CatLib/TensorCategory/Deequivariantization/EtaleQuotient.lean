/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:21:24 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.EtaleCenter
public import CatLib.TensorCategory.Deequivariantization.BraidedRecovery
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # De-equivariantization trivializing all transparent étale algebras

Choose the central representation embedding once, before the algebra is
given. Under recovery, every transparent étale carrier has underlying
object a sum of units. The tensor category of the quotient can retain
a nontrivial Müger center.
-/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u v w

/-- A common equivariantization in which all transparent étale algebras
belong to the representation kernel. The size of the quotient is computed
using the same finite group. -/
theorem etale_quotient (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [BraidedFusionCategory k C] :
    ∃ (G : Type w) (_ : Group G) (_ : Fintype G)
      (B : Type (max u v)) (_ : Category.{v} B) (_ : BraidedFusionCategory k B)
      (_ : CategoricalGroupAction G B) (_ : TensorGroupAction k G B)
      (_ : IsBraidedGroupAction G B)
      (E : LinearBraidedEquivalence k C (EquivariantObject G B)),
      fusionGlobalFPDim (C := B) k = fusionGlobalFPDim (C := C) k / Nat.card G ∧
      ∀ (A : C) [MonObj A], IsEtaleAlgebraObject A → (∀ X, Centralizes X A) →
        IsSumOfTensorUnits (E.equiv.functor.obj A).obj := by
  obtain ⟨G,g,fin,F,b,a,l,full,faith,tr,im⟩ :=
    exists_transparent_etale_representation k C
  let := braidedFusion F tr
  let := quotientBraided F tr
  obtain ⟨act,t,ba,e,lin,br,i,_⟩ := recovered F tr
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let E : LinearBraidedEquivalence k C (EquivariantObject G (Modules F)) :=
    { equiv := e }
  refine ⟨G,g,fin,Modules F,inferInstance,inferInstance,act,t,ba,E,dim_modules F tr,?_⟩
  intro A m et ha
  obtain ⟨V,⟨u⟩⟩ := im A et ha
  let J := (rightModuleMonad (algebra F).X).free
  exact (free_isSumOfTensorUnits F V).iso (J.mapIso u ≪≫ (i.app A).symm)

end CatLib.Deequivariantization
