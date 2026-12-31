/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:26:57 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.BraidFieldExtension

/-! # Splitting for arbitrary output objects and mixed colors

A biproduct decomposition of the output gives a sum of semisimple
submodules. The specified coloring embeds in the result on a single
repeated direct sum. Both constructions commute with finite index restriction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Fields
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open ArtinBraid Representation Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096

variable (k : Type*) [Field k] [CharZero k] [IsAlgClosed k]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]

theorem finite_index_braids (proof : External.PureBraids) (X S : C) (n : ℕ)
    (H : Subgroup (GroupOn n)) [H.FiniteIndex] :
    IsSemisimpleRepresentation ((actionOn k X S n).comp H.subtype) := by
  obtain ⟨m,P,s,⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) S
  let p (i : Fin m) := e.hom ≫ biproduct.π P i
  let ρ : Representation k H _ := (actionOn k X S n).comp H.subtype
  let σ (i : Fin m) : Representation k H _ := (actionOn k X (P i) n).comp H.subtype
  let f (i : Fin m) := Linear.leftComp k (BraidPadding.word X n) (p i)
  have inter (i : Fin m) (g : H) (v : P i ⟶ BraidPadding.word X n) :
      f i (σ i g v) = ρ g (f i v) := (Category.assoc (p i) v (BraidPadding.move X g.val)).symm
  let u (i) := IntertwiningMap.equivLinearMapAsModule (σ i) ρ
    ((f i).intertwiningMap_of_isIntertwiningMap (σ i) ρ (inter i))
  apply (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun i => LinearMap.range (u i)) ?_ ?_
  · intro i
    have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule (σ i)).mp
      (simple_braids k proof X (P i) n H)
    exact IsSemisimpleModule.range _
  apply top_unique
  intro v _
  let w (i) := biproduct.ι P i ≫ e.inv ≫ ρ.asModuleEquiv v
  have span : ∑ i, u i ((σ i).asModuleEquiv.symm (w i)) = v := by
    apply ρ.asModuleEquiv.injective
    rw [map_sum]
    change ∑ i, (e.hom ≫ biproduct.π P i) ≫ biproduct.ι P i ≫ e.inv ≫ ρ.asModuleEquiv v = _
    simp only [Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π P _)]
    rw [← Preadditive.sum_comp,biproduct.total,Category.id_comp,e.hom_inv_id_assoc]
  rw [← span]
  exact Submodule.sum_mem _ fun i _ => (le_iSup (fun i => LinearMap.range (u i)) i) ⟨_,rfl⟩

theorem braids (proof : External.PureBraids) (X S : C) (n : ℕ) :
    IsSemisimpleRepresentation (braidMultiplicityAction k X S n) := by
  have z := finite_index_braids k proof X S n ⊤
  rw [semisimple_iff_trace_separates] at z ⊢
  have eq : Set.range ((actionOn k X S n).comp (⊤ : Subgroup (GroupOn n)).subtype) =
      Set.range (actionOn k X S n) :=
    Function.Surjective.range_comp (fun g => ⟨⟨g,trivial⟩,rfl⟩) (actionOn k X S n)
  rw [eq] at z
  exact z

open ColoredBraid

variable {I : Type*} {n : ℕ} (w : Fin n → I) (A : I → C) [HasBiproduct A] (S : C)

theorem mixed_subgroup (proof : External.PureBraids) (H : Subgroup (GroupOn n))
    [H.FiniteIndex] (keep : H ≤ stabilizer w) :
    IsSemisimpleRepresentation ((multiplicityAction w k A S).comp (Subgroup.inclusion keep)) := by
  let ρ : Representation k H _ := (multiplicityAction w k A S).comp (Subgroup.inclusion keep)
  let σ : Representation k H _ := (actionOn k (⨁ A) S n).comp H.subtype
  let f := inclusion w k A S
  let u := IntertwiningMap.equivLinearMapAsModule ρ σ
    (f.intertwiningMap_of_isIntertwiningMap ρ σ fun g => intertwine w k A S (Subgroup.inclusion keep g))
  have hi : Function.Injective u :=
    σ.asModuleEquiv.symm.injective.comp ((inclusion_injective w k A S).comp ρ.asModuleEquiv.injective)
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp
    (finite_index_braids k proof (⨁ A) S n H)
  exact (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr
    (IsSemisimpleModule.of_injective u hi)

theorem mixed_braids (proof : External.PureBraids) :
    IsSemisimpleRepresentation (multiplicityAction w k A S) := by
  have : (stabilizer w).FiniteIndex := by
    apply Subgroup.finiteIndex_of_le (H := (endpointPerm n).ker)
    intro g hg
    change w ∘ endpointPerm n g = w
    rw [MonoidHom.mem_ker.mp hg]
    rfl
  exact mixed_subgroup k w A S proof (stabilizer w) le_rfl

end CatLib.Frobenius.Fields
