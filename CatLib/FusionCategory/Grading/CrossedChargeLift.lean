/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:42:43 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedTwistedCharge

/-! # Recognition of the lifted action on an actual grading

The remaining hexagon is the inverse of the product equation for the
twist. A twist with the specified neutral charge thus determines a
comparison with the given action on the neutral component.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory MonoidalLeftAction CategoricalGroupAction
open Functor.LaxMonoidal
open scoped MonoidalLeftAction Classical
attribute [local instance] FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096

section
variable {D : Type*} [Category* D] [MonoidalCategory D] {X Y U W m n : D}

theorem product_of_charge (q : m ⊗ Y ≅ U ⊗ m) (r : n ⊗ X ≅ Y ⊗ n)
    (p : (m ⊗ n) ⊗ X ≅ W ⊗ (m ⊗ n)) (f : U ≅ W)
    (e : f.hom ▷ (m ⊗ n) ≫ p.inv ≫ (α_ m n X).hom =
      (α_ U m n).inv ≫ q.inv ▷ n ≫ (α_ m Y n).hom ≫ m ◁ r.inv) :
    (α_ m n X).inv ≫ p.hom =
      m ◁ r.hom ≫ (α_ m Y n).inv ≫ q.hom ▷ n ≫ (α_ U m n).hom ≫ f.hom ▷ (m ⊗ n) := by
  apply (cancel_mono p.inv).mp
  apply (cancel_mono (α_ m n X).hom).mp
  simp only [Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id]
  rw [e,Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,Iso.hom_inv_id,id_whiskerRight,
    Category.id_comp,Iso.inv_hom_id_assoc,← whiskerLeft_comp,Iso.hom_inv_id,whiskerLeft_id]
end

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {D : Type (u+1)} [Category.{u} D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {γ : FusionGrading k D G} (B : CrossedBraiding γ) (hf : γ.IsFaithful)
local notation "P" => γ.component k D 1

/-- The pointwise comparison is the original twisted charge
after cancelling the neutral half-braiding. -/
def crossingOfTwist :
    letI := B.neutralBraided
    letI := BraidedFusionCategory.ofExisting k (γ.Component 1)
    ∀ {L : Discrete G ⥤ BraidedAut k (γ.Component 1)} [L.Monoidal],
      (FusionGrading.chargeOfCentral hf B.neutral_central).Twist L → B.LiftCrossing (P).ι L := by
  letI := B.neutralBraided
  letI := BraidedFusionCategory.ofExisting k (γ.Component 1)
  intro L _ t
  letI (g : G) : ((BraidedAut.action L).obj (Discrete.mk g)).Monoidal := (BraidedAut.instBraidedObjFunctorAction L (Discrete.mk g)).toMonoidal
  refine {
    iso := fun {g} {_} hm X => B.pass (t.charge g) hm X
    natural := fun {g} {_ _} hm hn f X => B.pass_natural (t.charge g) hm hn f X
    charge := fun {g} {_} hm {_ _} f => B.pass_charge (t.charge g) hm f
    right := fun {g} {_ _} hm hn p X => B.pass_right (t.charge g) hm hn p X
    tensor := ?_
    product := ?_ }
  · intro g m hm X Y
    let A := (BraidedAut.action L).obj (Discrete.mk g)
    rw [comp_μ A (P).ι]
    change _ ≫ m ◁ 𝟙 _ ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ (𝟙 _ ≫ (μ A X Y).hom) ▷ m
    rw [whiskerLeft_id,Category.id_comp,Category.id_comp]
    exact B.pass_tensor (t.charge g) hm X Y
  · intro g h m n hm hn X
    let i := (BraidedAut.actionMul L (Discrete.mk g) (Discrete.mk h)).app X
    refine product_of_charge _ _ _ ((P).ι.mapIso i) ?_
    have e := congrArg (γ.component k D (g*h)).ι.map (t.product g h X ⟨m,hm⟩ ⟨n,hn⟩)
    rw [← tensorHom_id _ n,← id_tensorHom m]
    unfold pass
    simp only [Iso.trans_inv,Iso.symm_inv,Category.assoc]
    exact e

end CatLib.CrossedBraiding
