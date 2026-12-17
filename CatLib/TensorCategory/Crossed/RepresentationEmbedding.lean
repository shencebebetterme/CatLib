/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:26:39 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Regular
public import CatLib.TensorCategory.Equivariantization.RepLinear

/-! # The Tannakian embedding into the gauged category (EGNO 8.24.3) -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction EquivariantObject
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] [CategoricalGroupAction G C] [TensorGroupAction k G C]
    {γ : FusionGrading k C G} (B : CrossedBraiding γ)

/-- The usual unit-copower representation functor, regarded in the
equivariantization, prior to choosing a braiding. -/
abbrev gaugedRep (k G C) [Field k] [Group G] [Category* C] [MonoidalCategory C] [Preadditive C]
    [Linear k C] [HasFiniteBiproducts C] [CategoricalGroupAction G C] [MonoidalGroupAction G C]
    [∀ g : G, (act C g).Additive] [∀ g : G, (act C g).Linear k] [MonoidalPreadditive C] [MonoidalLinear k C] :=
  RegularRep.functor k G C ⋙ Center.forget (EquivariantObject G C)

/-- On the image of every representation, the gauged crossing with any
equivariant object is precisely the canonical crossing of a copower of 1. -/
theorem gauging_rep_hom (V : FDRep k G) (Y : EquivariantObject G C) :
    letI := B.gauging
    (β_ ((gaugedRep k G C).obj V) Y).hom.hom = (RegularRep.crossing C V Y).hom.hom := by
  change (B.exchange (FiniteCopower.obj k V (𝟙_ C)) Y).hom = _
  apply FiniteCopower.hom_ext_right k V (𝟙_ C) Y.obj
  intro v
  rw [B.exchange_left, B.exchange_unit, RegularRep.ι_crossing, Category.assoc]

/-- The Tannakian representation inclusion preserves the gauged braiding. -/
@[instance_reducible] def gaugedRepBraided :
    letI := B.gauging
    (gaugedRep k G C).Braided := by
  letI := B.gauging
  refine { braided := fun V W => ?_ }
  apply EquivariantObject.Hom.ext
  have h := congrArg (fun f => f.f.hom) (Functor.LaxBraided.braided (F := RegularRep.functor k G C) V W)
  change (𝟙 _ ≫ (RegularRep.tensorBase C V W).hom) ≫ RegularRep.onMap C (β_ V W).hom =
    (β_ ((gaugedRep k G C).obj V) ((gaugedRep k G C).obj W)).hom.hom ≫ (𝟙 _ ≫ (RegularRep.tensorBase C W V).hom)
  rw [B.gauging_rep_hom, Category.id_comp, Category.id_comp]
  exact h

/-- Full faithfulness uses only the scalar endomorphisms of the tensor unit. -/
def gaugedRepFullyFaithful : (gaugedRep k G C).FullyFaithful :=
  (RegularRep.frame k G C).underlyingFullyFaithful (IsTensorCategory.unit_scalars (k := k) (C := C))

end CatLib.CrossedBraiding

