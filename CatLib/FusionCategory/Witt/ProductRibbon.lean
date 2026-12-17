/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:22:30 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ProductRibbonDescent
public import CatLib.FusionCategory.Witt.SimplePairs

/-! # Ribbon structures on braided products

A complementary pair of embeddings into a nondegenerate braided fusion
category determines the product ribbon from any two given ribbons.
On each pure tensor it is the tensor product of the two mapped twists.
No positivity is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt.Product
open CategoryTheory MonoidalCategory Limits PairBalancing
attribute [local instance] Abelian.hasFiniteBiproducts productBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y Z : Model k} (p : Product X Y Z)
    (r : RibbonStructure X.C) (s : RibbonStructure Y.C)

/-- The natural transformation obtained by specifying both components
on every pair of simple objects. -/
def pairTwistIso : 𝟭 Z.C ≅ 𝟭 Z.C :=
  Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed Z.C k)
    (IsMultifusionCategory.semisimple (k := k)) _ _
    (Equiv.piCongrLeft (fun i : SimpleClass Z.C => i.rep ≅ i.rep) p.simplePairs.1
      (fun ⟨i,j⟩ => p.simplePairs.2 i j ≪≫
        (p.F.mapIso (r.θ.app i.rep) ⊗ᵢ p.G.mapIso (s.θ.app j.rep)) ≪≫ (p.simplePairs.2 i j).symm))

theorem pairTwistIso_simple (i : SimpleClass X.C) (j : SimpleClass Y.C) :
    (p.pairTwistIso r s).hom.app (p.F.obj i.rep ⊗ p.G.obj j.rep) =
      p.F.map (r.θ.hom.app i.rep) ⊗ₘ p.G.map (s.θ.hom.app j.rep) := by
  let a := p.simplePairs.2 i j
  apply (cancel_epi a.hom).mp
  have n : a.hom ≫ (p.pairTwistIso r s).hom.app _ =
      (p.pairTwistIso r s).hom.app (p.simplePairs.1 (i,j)).rep ≫ a.hom :=
    (p.pairTwistIso r s).hom.naturality a.hom
  rw [n,pairTwistIso, Semisimple.isoOfSimpleComponents_hom_app,Equiv.piCongrLeft_apply_apply]
  change (a.hom ≫ _ ≫ a.inv) ≫ a.hom = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The simple-pair formula extends to arbitrary carriers by additivity
in each variable. -/
theorem pairTwistIso_app (V : X.C) (W : Y.C) :
    (p.pairTwistIso r s).hom.app (p.F.obj V ⊗ p.G.obj W) =
      p.F.map (r.θ.hom.app V) ⊗ₘ p.G.map (s.θ.hom.app W) := by
  apply Semisimple.map_ext_simple (p.F ⋙ tensorRight (p.G.obj W))
    (IsMultifusionCategory.semisimple k V)
  intro i f
  apply Semisimple.map_ext_simple (p.G ⋙ tensorLeft (p.F.obj i.rep))
    (IsMultifusionCategory.semisimple k W)
  intro j g
  change p.F.obj i.rep ◁ p.G.map g ≫ p.F.map f ▷ p.G.obj W ≫ _ =
    p.F.obj i.rep ◁ p.G.map g ≫ p.F.map f ▷ p.G.obj W ≫ _
  have n {U V : Z.C} (a : U ⟶ V) : a ≫ (p.pairTwistIso r s).hom.app V =
      (p.pairTwistIso r s).hom.app U ≫ a := (p.pairTwistIso r s).hom.naturality a
  have x : f ≫ r.θ.hom.app V = r.θ.hom.app i.rep ≫ f := r.θ.hom.naturality f
  have y : g ≫ s.θ.hom.app W = s.θ.hom.app j.rep ≫ g := s.θ.hom.naturality g
  rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc,n,p.pairTwistIso_simple,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← p.F.map_comp, ← p.F.map_comp,
    ← p.G.map_comp, ← p.G.map_comp,x,y]

omit [IsAlgClosed k] [CharZero k] in
/-- Componentwise twisting on the category of pure tensors. -/
def pairTwist (a : X.C × Y.C) : a ⟶ a := (r.θ.hom.app a.1, s.θ.hom.app a.2)

/-- Balancing is transported by the braided tensor functor on pairs. -/
def pairBalancing : BraidingTwist Z.C where
  θ := p.pairTwistIso r s
  tensor := by
    apply balanced_of_simples (IsMultifusionCategory.semisimple k)
    intro i j
    obtain ⟨⟨a,b⟩,rfl⟩ := p.simplePairs.1.surjective i
    obtain ⟨⟨c,d⟩,rfl⟩ := p.simplePairs.1.surjective j
    refine ⟨_,_,⟨(p.simplePairs.2 a b).symm⟩,⟨(p.simplePairs.2 c d).symm⟩,?_⟩
    let F := p.F.prod p.G ⋙ tensor Z.C
    let : F.Braided := FusionImage.pairBraided p.F p.G
      (fun V W => (p.centralizer _).mp (p.G.obj_mem_essImage W) V)
    exact balanced_map F (pairTwist r s) (p.pairTwistIso r s)
      (fun u => (p.pairTwistIso_app r s u.1 u.2).symm)
      (a.rep,b.rep) (c.rep,d.rep) (Prod.ext (r.tensor _ _) (s.tensor _ _))

omit [IsAlgClosed k] [CharZero k] in
/-- Exact pairings in the two factors combine componentwise. -/
@[instance_reducible] def pairDuality (V : X.C) (W : Y.C) :
    ExactPairing (V,W) ((Vᘁ : X.C),(Wᘁ : Y.C)) where
  coevaluation' := (η_ V (Vᘁ), η_ W (Wᘁ))
  evaluation' := (ε_ V (Vᘁ), ε_ W (Wᘁ))
  evaluation_coevaluation' := Prod.ext (ExactPairing.evaluation_coevaluation V (Vᘁ))
    (ExactPairing.evaluation_coevaluation W (Wᘁ))
  coevaluation_evaluation' := Prod.ext (ExactPairing.coevaluation_evaluation V (Vᘁ))
    (ExactPairing.coevaluation_evaluation W (Wᘁ))

/-- The product ribbon determined by the two factors. -/
def ribbon : RibbonStructure Z.C where
  toBraidingTwist := p.pairBalancing r s
  ribbon := by
    apply ribbon_of_simples (IsMultifusionCategory.semisimple k)
    intro i
    obtain ⟨⟨a,b⟩,rfl⟩ := p.simplePairs.1.surjective i
    apply (p.pairBalancing r s).ribbonObjects.prop_of_mono (p.simplePairs.2 a b).hom
    let F := p.F.prod p.G ⋙ tensor Z.C
    let := pairDuality a.rep b.rep
    exact ribbonObject_map F (p.pairBalancing r s) (pairTwist r s)
      (fun u => (p.pairTwistIso_app r s u.1 u.2).symm) (a.rep,b.rep) ((a.repᘁ : X.C),(b.repᘁ : Y.C))
      (Prod.ext (r.twist_evaluation (inferInstance : ExactPairing a.rep (a.repᘁ : X.C)))
        (s.twist_evaluation (inferInstance : ExactPairing b.rep (b.repᘁ : Y.C))))

/-- The product twist on a pure tensor. -/
theorem ribbon_pair (V : X.C) (W : Y.C) :
    (p.ribbon r s).θ.hom.app (p.F.obj V ⊗ p.G.obj W) =
      p.F.map (r.θ.hom.app V) ⊗ₘ p.G.map (s.θ.hom.app W) :=
  p.pairTwistIso_app r s V W

/-- The product of two scalar twists is the scalar on the corresponding
block, including blocks whose factors need not be simple. -/
theorem ribbon_pair_scalar {V : X.C} {W : Y.C} {a b : k}
    (hV : r.θ.hom.app V = a • 𝟙 V) (hW : s.θ.hom.app W = b • 𝟙 W) :
    (p.ribbon r s).θ.hom.app (p.F.obj V ⊗ p.G.obj W) = (a * b) • 𝟙 (p.F.obj V ⊗ p.G.obj W) := by
  erw [p.ribbon_pair,hV,hW,p.F.map_smul,p.G.map_smul,p.F.map_id V,p.G.map_id W]
  simp [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, mul_smul]
  exact smul_comm ..

end CatLib.Witt.Product
