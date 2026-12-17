/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:48:04 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionBidualBlocks
public import CatLib.FusionCategory.Center.RegularTrace
public import CatLib.FusionCategory.Dimension.UnitTrace

/-! # Maschke splitting for the center of an arbitrary multifusion category -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [MultifusionCategory k C]

omit [IsAlgClosed k] in
private theorem trace_conjugate {X Y : C} (e : X ≅ Y) (f : X ⟶ (doubleDual C).obj X) :
    leftQuantumTrace (e.inv ≫ f ≫ (doubleDual C).map e.hom) = leftQuantumTrace f := by
  rw [leftQuantumTrace_cyclic, Category.assoc, ← Functor.map_comp, e.hom_inv_id]
  erw [(doubleDual C).map_id, Category.comp_id]

/-- The Drinfeld trace on induction of the unit is the sum of the unclosed
simple blocks after taking their paired traces in the original category. -/
theorem inductionUnit_pairedTrace [Fintype (SimpleClass C)]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    (leftQuantumTrace (centerDrinfeld (centralInductionObj k (𝟙_ C)))).asHom =
      ∑ i, (BlockMorita.pairedUnitTrace k (s i)).asHom := by
  let W (i : SimpleClass C) := (i.rep ⊗ (𝟙_ C)) ⊗ (i.repᘁ : C)
  let A := centralInductionObj k (𝟙_ C)
  rw [induction_drinfeld_trace_sum]
  change (End.linearEquiv (R := k) (X := 𝟙_ C)) (∑ _, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (leftQuantumTrace (biproduct.ι W i ≫ centerDrinfeld A ≫ (doubleDual C).map (biproduct.π W i))).asHom = _
  apply congrArg End.asHom
  unfold BlockMorita.pairedUnitTrace
  rw [← induction_unit_drinfeld_diagonal k i (s i)]
  unfold unitSummandι unitSummandπ
  rw [Functor.map_comp]
  simp only [Category.assoc]
  exact (by
    simpa only [Category.assoc, Functor.map_comp] using
      (trace_conjugate k (unitSummandIso i) (biproduct.ι W i ≫ centerDrinfeld A ≫ (doubleDual C).map (biproduct.π W i))).symm)

/-- In characteristic zero the central adjunction unit splits, whether or
not the unit is simple and whether or not the category is indecomposable. -/
theorem inductionUnit_split_of_multifusion [CharZero k] :
    IsSplitMono ((FusionCategory.centralInductionAdjunction k C).unit.app (𝟙_ (Center C))) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let A := centralInductionObj k (𝟙_ C)
  let s (i : SimpleClass C) := (semisimple_iso_doubleDual k (IsMultifusionCategory.semisimple (k := k)) i.rep).some
  have under : IsIso (leftQuantumTrace (centerDrinfeld A)).asHom := by
    rw [inductionUnit_pairedTrace k s]
    exact BlockMorita.pairedUnitTrace_sum_isIso k s
  obtain ⟨m, hm⟩ := induction_left_unit (C := C) k
  obtain ⟨f, hf⟩ := regular_trace_unit (drinfeldIso A).hom (inductionUnit k) m hm
  let : IsIso ((Center.forget C).map (inductionUnit (C := C) k ≫ f)) := by
    rw [hf]
    change IsIso (leftQuantumTrace (drinfeldIso A).hom.f).asHom
    rw [centerDrinfeldIso_underlying]
    exact under
  let : IsIso (inductionUnit (C := C) k ≫ f) := isIso_of_reflects_iso _ (Center.forget C)
  exact IsSplitMono.mk' ⟨f ≫ inv (inductionUnit k ≫ f), by
    change inductionUnit k ≫ f ≫ _ = _
    rw [← Category.assoc, IsIso.hom_inv_id]; rfl⟩

/-- Every central object in characteristic zero is injective. -/
theorem injective_of_multifusion [CharZero k] (Z : Center C) : Injective Z := by
  let a := FusionCategory.centralInductionAdjunction k C
  let i := a.unit.app (𝟙_ (Center C))
  let : IsSplitMono i := inductionUnit_split_of_multifusion k
  let : Projective (𝟙_ C) := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
  let : Injective (𝟙_ C) := injective_of_projective _
  let : Injective ((FusionCategory.centralInduction k C).obj (𝟙_ C)) :=
    Injective.injective_of_adjoint a _
  let : Injective ((Center.forget C ⋙ FusionCategory.centralInduction k C).obj (𝟙_ (Center C))) :=
    inferInstanceAs (Injective ((FusionCategory.centralInduction k C).obj (𝟙_ C)))
  have iu : Injective (𝟙_ (Center C)) := {
    factors := fun f g _ => by
      refine ⟨Injective.factorThru (f ≫ i) g ≫ retraction i, ?_⟩
      rw [← Category.assoc, Injective.comp_factorThru, Category.assoc, IsSplitMono.id, Category.comp_id] }
  let t := tensorLeftAdjunction Z (Zᘁ)
  let := (tensorLeftAdjunction (Zᘁ) ((Zᘁ)ᘁ)).isRightAdjoint
  exact Injective.of_iso (ρ_ Z) (Injective.injective_of_adjoint t _)

end CatLib.FusionCenter