/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:30:30 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.MultiplicityBasis

/-! # Extension of arbitrary Hom spaces in a braided comparison

Simple columns span after changing scalars. A decomposition of the source
lets us use this argument on each summand, which is needed for word models
with nonsimple source.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Fields
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 870000

open Semisimple Module
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096

variable {K k I : Type*} [Field K] [Field k] [IsAlgClosed K] [IsAlgClosed k]
  {B C : Type*} [Category* B] [Category* C] [BraidedFusionCategory K B] [BraidedFusionCategory k C]
  (a : BraidedBaseChange K k B C)

open Limits

variable (S X : B)

omit [IsAlgClosed k] in
theorem map_span (f : a.F.obj S ⟶ a.F.obj X) :
    f ∈ Submodule.span k (Set.range (fun g : S ⟶ X => a.F.map g)) := by
  obtain ⟨m,s,⟨e⟩⟩ := exists_rep_decomposition K S
  let P (i : Fin m) := (s i).rep
  let q (i) := e.hom ≫ biproduct.π P i
  let u (i) := biproduct.ι P i ≫ e.inv
  have tot : ∑ i, q i ≫ u i = 𝟙 S := by
    simp only [q,u,Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π P _)]
    rw [← Preadditive.sum_comp,biproduct.total,Category.id_comp,Iso.hom_inv_id]
  have exp : ∑ i, a.F.map (q i) ≫ a.F.map (u i) ≫ f = f := by
    simp only [← Category.assoc,← Functor.map_comp,← Preadditive.sum_comp,← a.F.map_sum,
      tot,a.F.map_id,Category.id_comp]
  rw [← exp]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨c,eq,_⟩ := extend_columns a (s i) (finBasis K ((s i).rep ⟶ X))
  let v := a.F.map (u i) ≫ f
  change a.F.map (q i) ≫ v ∈ _
  rw [← c.sum_repr v,Preadditive.comp_sum]
  apply Submodule.sum_mem
  intro j _
  rw [Linear.comp_smul,eq,← Functor.map_comp]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

omit [IsAlgClosed k] in
theorem map_basis [Fintype I] (b : Basis I K (S ⟶ X)) :
    ∃ c : Basis I k (a.F.obj S ⟶ a.F.obj X), ∀ i, c i = a.F.map (b i) := by
  let g (i) := a.F.map (b i)
  have span : ⊤ ≤ Submodule.span k (Set.range g) := by
    have incl : Submodule.span k (Set.range (fun v : S ⟶ X => a.F.map v)) ≤
        Submodule.span k (Set.range g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,rfl⟩
      change a.F.map v ∈ Submodule.span k (Set.range g)
      rw [← b.sum_repr v,a.F.map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [a.map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    exact fun v _ => incl (map_span a S X v)
  have rk : Fintype.card I = finrank k (a.F.obj S ⟶ a.F.obj X) :=
    (finrank_eq_card_basis b).symm.trans (a.finrank _ _)
  exact ⟨basisOfTopLeSpanOfCardEqFinrank g span rk,
    fun i => congrFun (coe_basisOfTopLeSpanOfCardEqFinrank g span rk) i⟩

end CatLib.Frobenius.Fields
