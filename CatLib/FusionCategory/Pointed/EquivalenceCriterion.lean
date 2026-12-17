/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:26:08 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.UnitCount
public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import CatLib.FusionCategory.Dimension.Dominant

/-! # Equivalence by the kernel on invertible simples -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D]

/-- For a tensor functor with pointed source and equal global dimensions,
it suffices to check reflection of the tensor unit on simples. -/
theorem pointed_equivalence_iff (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    (p : IsPointedTensorCategory (C := C))
    (dim : fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := C) k) :
    F.IsEquivalence ↔ ∀ X : C, Simple X → Nonempty (F.obj X ≅ 𝟙_ D) → Nonempty (X ≅ 𝟙_ C) := by
  constructor
  · rintro h X _ ⟨e⟩
    exact ⟨F.preimageIso (e ≪≫ Functor.Monoidal.εIso F)⟩
  intro ker
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k D
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  let (i : SimpleClass C) : Simple (F.obj i.rep) := ((p _ inferInstance).map F).simple
  let f (i : SimpleClass C) := SimpleClass.of (F.obj i.rep)
  have inj : Function.Injective f := by
    intro i j eq
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp eq
    obtain ⟨Y,⟨t⟩,⟨s⟩⟩ := p j.rep inferInstance
    have hy : IsTensorInvertible Y := ⟨j.rep,⟨s⟩,⟨t⟩⟩
    obtain ⟨u⟩ := ker (i.rep ⊗ Y) ((p _ inferInstance).tensor hy).simple
      ⟨(Functor.Monoidal.μIso F _ _).symm ≪≫ (e ⊗ᵢ Iso.refl _) ≪≫
        Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso t ≪≫ (Functor.Monoidal.εIso F).symm⟩
    have r : i.rep ≅ j.rep := (ρ_ _).symm ≪≫ (Iso.refl _ ⊗ᵢ s.symm) ≪≫
      (α_ _ _ _).symm ≪≫ (u ⊗ᵢ Iso.refl _) ≪≫ λ_ _
    simpa using SimpleClass.of_eq_iff.mpr ⟨r⟩
  have rank : Nat.card (SimpleClass D) ≤ Nat.card (SimpleClass C) := by
    have t := rank_le_globalFPDim (C := D) k
    rw [dim,(pointed_iff_globalFPDim_eq_rank k).mp p] at t
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact_mod_cast t
  have sur := (inj.bijective_of_nat_card_le rank).surjective
  have dom : IsDominant F := by
    intro Y
    obtain ⟨n,V,hV,⟨b⟩⟩ := IsMultifusionCategory.semisimple k Y
    have lift (i : Fin n) : ∃ X, Nonempty (F.obj X ≅ V i) := by
      let := hV i
      obtain ⟨j,hj⟩ := sur (SimpleClass.of (V i))
      exact ⟨j.rep,SimpleClass.of_eq_iff.mp hj⟩
    choose X hX using lift
    let e : F.obj (⨁ X) ≅ Y := F.mapBiproduct X ≪≫ biproduct.mapIso (fun i => (hX i).some) ≪≫ b.symm
    exact ⟨⨁ X,_,𝟙 _,e.hom,inferInstance,inferInstance⟩
  exact (isEquivalence_iff_globalFPDim_of_dominant k F dom).mpr dim.symm

end CatLib
