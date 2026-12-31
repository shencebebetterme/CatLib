/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:24:26 +08:00
-/
module
public import CatLib.FusionCategory.IsotypicBasis
public import CatLib.FusionCategory.Finiteness.CommonBraidedForm

/-! # Bases of multiplicity spaces over a common field of definition

Images of inclusions from a simple object remain independent over the
larger field since the same projections extract their coefficients.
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

theorem simple_iff (S : B) : Simple S ↔ Simple (a.F.obj S) := by
  constructor
  · intro h
    obtain ⟨n,V,_,⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) (a.F.obj S)
    apply CategoryTheory.Semisimple.simple_of_finrank_end_eq_one (k := k) e
    rw [← a.finrank,finrank_endomorphism_simple_eq_one K S]
  intro h
  obtain ⟨n,V,_,⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := K) S
  apply CategoryTheory.Semisimple.simple_of_finrank_end_eq_one (k := K) e
  rw [a.finrank,finrank_endomorphism_simple_eq_one k _]

variable [Fintype I] (i : SimpleClass B) {X : B} (b : Basis I K (i.rep ⟶ X))

omit [IsAlgClosed k] [Fintype I] in
theorem map_inclusions :
    LinearIndependent k (fun j => a.F.map (b j)) := by
  have id_ne : 𝟙 (a.F.obj i.rep) ≠ 0 := by
    rw [← a.F.map_id,← a.F.map_zero]
    exact a.F.map_injective.ne (id_nonzero i.rep)
  rw [linearIndependent_iff']
  intro s c zero j jmem
  have z := congrArg (fun f => f ≫ a.F.map (projectionOfBasis K i b j)) zero
  have e (l : I) : a.F.map (b l) ≫ a.F.map (projectionOfBasis K i b j) =
      if l = j then 𝟙 (a.F.obj i.rep) else 0 := by
    rw [← a.F.map_comp,comp_projectionOfBasis,Basis.repr_self,Finsupp.single_apply]
    split_ifs <;> simp_all only [one_smul,zero_smul,a.F.map_id,a.F.map_zero]
  apply smul_left_injective k id_ne
  simpa [Preadditive.sum_comp,Linear.smul_comp,e,smul_ite,jmem] using z

omit [IsAlgClosed k] in
theorem extend_columns :
    ∃ c : Basis I k (a.F.obj i.rep ⟶ a.F.obj X),
      (∀ j, c j = a.F.map (b j)) ∧
      ∀ f j, c.repr (a.F.map f) j = a.field (b.repr f j) := by
  let u := fun j => a.F.map (b j)
  have hu := map_inclusions a i b
  have rk : Fintype.card I = finrank k (a.F.obj i.rep ⟶ a.F.obj X) :=
    (finrank_eq_card_basis b).symm.trans (a.finrank _ _)
  let c : Basis I k (a.F.obj i.rep ⟶ a.F.obj X) :=
    basisOfLinearIndependentOfCardEqFinrank' u hu rk
  have e (j) : c j = a.F.map (b j) := by rw [show ⇑c = u from
    coe_basisOfLinearIndependentOfCardEqFinrank' u hu rk]
  refine ⟨c,e,?_⟩
  intro f j
  have d : a.F.map f = ∑ l, a.field (b.repr f l) • c l := by
    simp only [e,← a.map_smul,← a.F.map_sum,b.sum_repr]
  rw [d]
  simp [Finsupp.finsetSum_apply,Basis.repr_self,Finsupp.single_apply]

end CatLib.Frobenius.Fields
