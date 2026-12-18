/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:11:56 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.CategoryTheory.Monoidal.SumOfUnits
public import CatLib.CategoryTheory.Semisimple.Closure
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit

/-! # Trivial objects in a tensor category -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace IsSumOfTensorUnits

section
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] {X Y : C}

theorem iso (h : IsSumOfTensorUnits X) (e : X ≅ Y) : IsSumOfTensorUnits Y := by
  obtain ⟨n, ⟨t⟩⟩ := h
  exact ⟨n, ⟨e.symm ≪≫ t⟩⟩

theorem unit : IsSumOfTensorUnits (𝟙_ C) :=
  ⟨1, ⟨(biproductUniqueIso (fun _ : Fin 1 => 𝟙_ C)).symm⟩⟩

theorem sum {ι : Type} [Finite ι] {V : ι → C} (h : ∀ i, IsSumOfTensorUnits (V i)) :
    IsSumOfTensorUnits (⨁ V) := by
  classical
  choose n e using h
  let := Fintype.ofFinite ι
  let t := Fintype.equivFin (Σ i, Fin (n i))
  exact ⟨_, ⟨biproduct.mapIso (fun i => (e i).some) ≪≫
    biproductBiproductIso (fun i => Fin (n i)) (fun _ _ => 𝟙_ C) ≪≫
    biproduct.whiskerEquiv t (fun _ => eqToIso (by rfl))⟩⟩

theorem simple [Simple (𝟙_ C)] [Simple X] (h : IsSumOfTensorUnits Y)
    {f : X ⟶ Y} (ne : f ≠ 0) : Nonempty (X ≅ 𝟙_ C) := by
  obtain ⟨n, ⟨e⟩⟩ := h
  by_contra no
  apply ne
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro j
  rw [zero_comp, zero_comp]
  by_contra nz
  let := (isIso_iff_nonzero _).mpr nz
  exact no ⟨asIso ((f ≫ e.hom) ≫ biproduct.π _ j)⟩

theorem of_semisimple [Simple (𝟙_ C)] (ss : IsFiniteSemisimple Y)
    (test : ∀ (Z : C) [Simple Z] (f : Z ⟶ Y), f ≠ 0 → Nonempty (Z ≅ 𝟙_ C)) :
    IsSumOfTensorUnits Y := by
  obtain ⟨n,V,s,⟨e⟩⟩ := ss
  refine ⟨n, ⟨e ≪≫ biproduct.mapIso fun i => ?_⟩⟩
  let := s i
  exact (test (V i) (biproduct.ι V i ≫ e.inv) (by
    intro z
    apply id_nonzero (V i)
    simpa using congrArg (fun f => f ≫ e.hom ≫ biproduct.π V i) z)).some

/-- Testing factorization through a subobject on maps out of the unit
suffices to test it on maps from arbitrary trivial objects. -/
theorem factor (h : IsSumOfTensorUnits X) {A : C} (i : A ⟶ Y)
    (t : ∀ f : 𝟙_ C ⟶ Y, ∃ g, g ≫ i = f) (p : X ⟶ Y) : ∃ q, q ≫ i = p := by
  obtain ⟨n, ⟨e⟩⟩ := h
  let V := fun _ : Fin n => 𝟙_ C
  choose g hg using fun j => t (biproduct.ι V j ≫ e.inv ≫ p)
  refine ⟨e.hom ≫ biproduct.desc g, ?_⟩
  apply (cancel_epi e.inv).mp
  rw [Category.assoc, e.inv_hom_id_assoc]
  apply biproduct.hom_ext'
  intro j
  rw [biproduct.ι_desc_assoc, hg]

end

variable (k : Type*) [Field k] {C : Type*} [Category* C] [TensorCategory k C] {X Y : C}

include k in
theorem subobject (h : IsSumOfTensorUnits Y) (f : X ⟶ Y) [Mono f] :
    IsSumOfTensorUnits X := by
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  have ss : IsFiniteSemisimple Y := by
    obtain ⟨n,e⟩ := h
    exact ⟨n, fun _ => 𝟙_ C, fun _ => inferInstance, e⟩
  apply of_semisimple (ss.subquotient (LocallyFinite.finite_length (k := k)) ⟨X,f,𝟙 X,inferInstance,inferInstance⟩)
  exact fun Z _ g ne => h.simple (f := g ≫ f) (fun z => ne ((cancel_mono f).mp (by simpa using z)))

include k in
theorem quotient (h : IsSumOfTensorUnits X) (p : X ⟶ Y) [Epi p] :
    IsSumOfTensorUnits Y := by
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  have ss : IsFiniteSemisimple X := by
    obtain ⟨n,e⟩ := h
    exact ⟨n, fun _ => 𝟙_ C, fun _ => inferInstance, e⟩
  let := (ss.quotient p (LocallyFinite.finite_length (k := k) _)).2
  exact h.subobject k (section_ p)

end IsSumOfTensorUnits
end CatLib
