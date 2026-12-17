/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:48:26 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PointedCentralizer
public import CatLib.FusionCategory.Grading.Nilpotence

/-! # Maximal symmetric subcategories of nilpotent braided categories (EGNO 9.14.12)

If a subcategory of the adjoint of K′ has adjoint in K, it belongs to the
commutator of K and its own objects centralize one another. It centralizes
K as well, so maximality forces it into K. Iteration along the upper
central series starts this descent at the tensor unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

/-- The adjoint fusion subcategory on the ambient simple labels. -/
def adjoint (S : Sub) : Sub :=
  (tensorSerreClosure_isTensor (C := C) _ : IsTensorSubcategory (adjointSubcategory S.property)).simpleClasses (k := k)

omit [Fintype (SimpleClass C)] in
theorem property_adjoint (S : Sub) : S.adjoint.property = adjointSubcategory S.property :=
  IsTensorSubcategory.simpleClasses_property _

theorem adjoint_le_self (S : Sub) : S.adjoint ≤ S := by
  apply (property_le_iff ..).mp
  rw [property_adjoint]
  intro X hx
  apply hx _ S.isTensor (S.isTensor.serre k)
  rintro Y ⟨Z,hz,_,⟨e⟩⟩
  exact S.isTensor.of_iso e.symm (S.isTensor.tensor hz (S.isTensor.dual hz).2)

omit [Fintype (SimpleClass C)] in
/-- If the adjoint of S lies in K, then every simple in S is one of
the generators of the commutator of K. -/
theorem le_commutator_of_adjoint_le (S K : Sub) (h : S.adjoint ≤ K) :
    S.property ≤ commutatorSubcategory K.property := by
  intro X hx
  apply ((tensorSerreClosure_isTensor _ : IsTensorSubcategory (commutatorSubcategory K.property)).iff_support k X).mpr
  intro i hi
  have mem := (S.simple_rep i).mpr (hx i hi)
  have square : adjointSubcategory S.property (i.rep ⊗ i.repᘁ) :=
    fun _ _ _ closed => closed _ ⟨i.rep,mem,inferInstance,⟨Iso.refl _⟩⟩
  have incl := (property_le_iff ..).mpr h
  rw [property_adjoint] at incl
  exact fun _ _ _ closed => closed _ ⟨inferInstance,incl _ square⟩

/-- EGNO 9.14.12. Maximality is taken among all symmetric fusion
subcategories of the given category. -/
theorem adjoint_centralizer_le_of_maximal_symmetric (K : Sub)
    (hm : Maximal (fun S : Sub => S ≤ S.centralizer) K) (nil : IsNilpotentFusion C) :
    K.centralizer.adjoint ≤ K := by
  let A := K.centralizer.adjoint
  have cp : A.property ≤ braidedCentralizer (commutatorSubcategory K.property) := by
    rw [show A.property = _ from K.centralizer.property_adjoint, centralizerClasses_property]
    exact adjoint_centralizer_le_centralizer_commutator K
  have step (S : Sub) (hs : S ≤ A) (down : S.adjoint ≤ K) : S ≤ K := by
    have sK := hs.trans K.centralizer.adjoint_le_self
    have com := S.le_commutator_of_adjoint_le K down
    have sym : S ≤ S.centralizer := by
      apply (property_le_iff ..).mp
      rw [centralizerClasses_property]
      exact (((property_le_iff ..).mpr hs).trans cp).trans (braidedCentralizer_antitone com)
    have join : K ⊔ S ≤ (K ⊔ S).centralizer := by
      rw [centralizer_sup]
      exact sup_le (le_inf hm.prop ((le_centralizer_iff ..).mp sK)) (le_inf sK sym)
    exact le_sup_right.trans (hm.le_of_ge join le_sup_left)
  have lower (n : ℕ) (S : Sub) (hs : S ≤ A)
      (lo : adjointSubcategory^[n] S.property ≤ K.property) : S ≤ K := by
    induction n generalizing S with
    | zero => exact (property_le_iff ..).mp lo
    | succ n ih =>
      apply step S hs
      apply ih S.adjoint (S.adjoint_le_self.trans hs)
      simpa only [property_adjoint, Function.iterate_succ_apply] using lo
  obtain ⟨n,hn⟩ := nil
  apply lower n A le_rfl
  have e (m : ℕ) : adjointSubcategory^[m] (⊤ : ObjectProperty C) = tensorUpperCentral m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',ih,tensorUpperCentral]
  refine ((adjointSubcategory_mono.iterate n) (le_top : A.property ≤ ⊤)).trans ?_
  rw [e]
  intro X hx
  obtain ⟨m,⟨i⟩⟩ := (hn X).mp hx
  exact K.isTensor.of_iso i.symm (K.isTensor.sum _ fun _ => K.isTensor.unit)

end CatLib.ClosedSimpleClasses

