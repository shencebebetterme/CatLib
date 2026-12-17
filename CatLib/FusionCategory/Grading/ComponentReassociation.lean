/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:08:56 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.OrthogonalFunctor
public import CatLib.CategoryTheory.Monoidal.ReassociationFunctor
public import CatLib.FusionCategory.Grading.PicardHomogeneous
public import CatLib.FusionCategory.Grading.PicardRatio

/-!
# The balanced reassociation extracted from a faithful grading

The four module and balance squares are ambient pentagons involving
one neutral object. On forgetting the component tags, the extracted
reassociation is the original associator. Its pentagons therefore hold
before any scalar correction.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§§6 and 8.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G) (hf : γ.IsFaithful)
attribute [local instance] neutralFusionCategory

local notation "sys" => γ.picardMultiplication hf

/-- Forget the tags of the orthogonal union of the component categories. -/
abbrev forgetPieces : (sys).Homogeneous ⥤ C :=
  OrthogonalSum.fold (D := fun g => γ.Component g) (fun g => (γ.component k C g).ι)

instance : (γ.forgetPieces hf).Full :=
  OrthogonalSum.fold_full _ (fun x y f h => γ.hom_eq_zero_of_ne x.property y.property h f)

/-- The ambient associator is linear in the two outside actions and balanced
in the two inside actions. All four squares are pentagons. -/
theorem componentAssociator_compatible (g h l : G) :
    BalancedBifunctor.IsReassociation (γ.componentProduct.{u,u+1} hf g h).outer
      (γ.componentProductTo.{u,u+1} hf (mul_assoc g h l)).outer
      (γ.componentProduct.{u,u+1} hf h l).outer
      (γ.componentProduct.{u,u+1} hf g (h*l)).outer (γ.componentAssociator g h l) where
  left A m n p := by
    apply ObjectProperty.hom_ext
    change (α_ A.obj (m.obj ⊗ n.obj) p.obj).inv ≫
          ((α_ A.obj m.obj n.obj).inv ⊗ₘ 𝟙 p.obj) ≫ (α_ (A.obj ⊗ m.obj) n.obj p.obj).hom =
      A.obj ◁ (α_ m.obj n.obj p.obj).hom ≫ (α_ A.obj m.obj (n.obj ⊗ p.obj)).inv
    rw [← id_tensorHom]
    exact pentagon_inv_inv_hom A.obj m.obj n.obj p.obj
  right A m n p := by
    apply ObjectProperty.hom_ext
    change (α_ (m.obj ⊗ n.obj) p.obj A.obj).hom ≫ (α_ m.obj n.obj (p.obj ⊗ A.obj)).hom =
      (α_ m.obj n.obj p.obj).hom ▷ A.obj ≫ (α_ m.obj (n.obj ⊗ p.obj) A.obj).hom ≫
        (𝟙 m.obj ⊗ₘ (α_ n.obj p.obj A.obj).hom)
    rw [id_tensorHom, pentagon]
  balance₁ A m n p := by
    apply ObjectProperty.hom_ext
    change ((α_ m.obj A.obj n.obj).hom ⊗ₘ 𝟙 p.obj) ≫ (α_ m.obj (A.obj ⊗ n.obj) p.obj).hom =
      (α_ (m.obj ⊗ A.obj) n.obj p.obj).hom ≫ (α_ m.obj A.obj (n.obj ⊗ p.obj)).hom ≫
        (𝟙 m.obj ⊗ₘ (α_ A.obj n.obj p.obj).inv)
    rw [tensorHom_id, id_tensorHom, ← pentagon_assoc, whiskerLeft_hom_inv, Category.comp_id]
  balance₂ A m n p := by
    apply ObjectProperty.hom_ext
    change ((α_ m.obj n.obj A.obj).inv ⊗ₘ 𝟙 p.obj) ≫ (α_ (m.obj ⊗ n.obj) A.obj p.obj).hom ≫
        (α_ m.obj n.obj (A.obj ⊗ p.obj)).hom =
      (α_ m.obj (n.obj ⊗ A.obj) p.obj).hom ≫ (𝟙 m.obj ⊗ₘ (α_ n.obj A.obj p.obj).hom)
    rw [tensorHom_id, id_tensorHom, ← pentagon, inv_hom_whiskerRight_assoc]

/-- Retagging changes the degree witness while leaving the underlying
tensor product in `C` unchanged. -/
def componentRetag {g h l : G} (e : g*h = l) :
    (sys).products.functor g h ≅
      (γ.componentProductTo.{u,u+1} hf e).tensor.obj.toFunctor ⋙ (sys).tag l := by
  subst l
  exact Iso.refl _

theorem forgetPieces_retag {g h l : G} (e : g*h = l) (x : γ.Component g) (y : γ.Component h) :
    (γ.forgetPieces hf).map ((γ.componentRetag hf e).hom.app (x,y)) = 𝟙 (x.obj ⊗ y.obj) := by
  subst l
  exact (γ.forgetPieces hf).map_id _

private theorem retag_induction {g h l : G} (e : g*h = l)
    (motive : ∀ Q : BimoduleTensorProduct.{u,u+1} k (γ.Component 1) (γ.Component 1) (γ.Component 1)
      (γ.Component g) (γ.Component h) (γ.Component l),
      ((sys).products.functor g h ≅ Q.tensor.obj.toFunctor ⋙ (sys).tag l) → Prop)
    (t : motive (γ.componentProductTo hf e) (γ.componentRetag hf e)) :
    motive ((sys).productTo e) ((sys).tagProductIso e) := by
  subst l
  exact t

/-- Choose a balanced comparison with the specified ambient value in `C`. -/
theorem exists_component_reassociation (g h l : G) :
    ∃ b : (sys).tripleLeft g h l ≅ (sys).tripleRight g h l,
      BalancedBifunctor.IsReassociation ((sys).product g h).outer
        ((sys).productTo (mul_assoc g h l)).outer ((sys).product h l).outer
        ((sys).product g (h*l)).outer b ∧
      ∀ (m : γ.Component g) (n : γ.Component h) (p : γ.Component l),
        (γ.forgetPieces hf).map (((sys).tagProductIso (mul_assoc g h l)).hom.app
          (γ.componentMul m n,p) ≫ ((sys).tag (g*(h*l))).map (b.hom.app (m,n,p))) =
            (α_ m.obj n.obj p.obj).hom := by
  let test := fun (Q : BimoduleTensorProduct.{u,u+1} k (γ.Component 1) (γ.Component 1)
      (γ.Component 1) (γ.Component (g*h)) (γ.Component l) (γ.Component (g*(h*l))))
      (s : (sys).products.functor (g*h) l ≅ Q.tensor.obj.toFunctor ⋙ (sys).tag (g*(h*l))) =>
    ∃ b : ((sys).product g h).tensor.obj.tripleLeft Q.tensor.obj ≅
          ((sys).product h l).tensor.obj.tripleRight ((sys).product g (h*l)).tensor.obj,
      BalancedBifunctor.IsReassociation ((sys).product g h).outer Q.outer
        ((sys).product h l).outer ((sys).product g (h*l)).outer b ∧
      ∀ (m : γ.Component g) (n : γ.Component h) (p : γ.Component l),
        (γ.forgetPieces hf).map (s.hom.app (γ.componentMul m n,p) ≫
          ((sys).tag (g*(h*l))).map (b.hom.app (m,n,p))) = (α_ m.obj n.obj p.obj).hom
  apply γ.retag_induction hf (mul_assoc g h l) test
  refine ⟨γ.componentAssociator g h l, γ.componentAssociator_compatible hf g h l, ?_⟩
  intro m n p
  erw [Functor.map_comp, γ.forgetPieces_retag, Category.id_comp]
  exact OrthogonalSum.fold_map (D := fun i => γ.Component i) (fun i => (γ.component k C i).ι)
    ((γ.componentAssociator g h l).hom.app (m,n,p))

/-- The original associativity isomorphisms, now on the universal products. -/
def picardReassociation : (sys).Reassociation :=
  fun g h l => (γ.exists_component_reassociation hf g h l).choose

/-- The extracted reassociation satisfies all four balance and action squares. -/
theorem picardReassociation_compatible : (sys).CompatibleReassociation (γ.picardReassociation hf) :=
  fun g h l => (γ.exists_component_reassociation hf g h l).choose_spec.1

local notation "A" => OrthogonalSum.Products.Comparisons.reassociation
  (PicardMultiplication.comparisons (sys) (γ.picardReassociation hf))

/-- Evaluation in `C` takes the comparison on a given triple to the ambient associator. -/
theorem forgetPieces_associator (X Y Z : (sys).Homogeneous) :
    (γ.forgetPieces hf).map ((A).α X Y Z) =
      (α_ ((γ.forgetPieces hf).obj X) ((γ.forgetPieces hf).obj Y) ((γ.forgetPieces hf).obj Z)).hom :=
  (γ.exists_component_reassociation hf X.degree Y.degree Z.degree).choose_spec.2 X.obj Y.obj Z.obj

/-- The forgetful functor carries the full product on arrows to `f ⊗ₘ g`.
In distinct degrees this uses bilinearity, including on zero objects. -/
theorem forgetPieces_map {X X' Y Y' : (sys).Homogeneous} (f : X ⟶ X') (g : Y ⟶ Y') :
    (γ.forgetPieces hf).map ((A).map f g) =
      ((γ.forgetPieces hf).map f ⊗ₘ (γ.forgetPieces hf).map g) := by
  let D := (sys).homogeneousGrading (γ.picardReassociation hf)
  induction f using OrthogonalSum.hom_induction with
  | zero => rw [D.map_zero_left, Functor.map_zero, Functor.map_zero]; simp [MonoidalCategory.tensorHom_def]
  | single i f =>
    induction g using OrthogonalSum.hom_induction with
    | zero => rw [D.map_zero_right, Functor.map_zero, Functor.map_zero]; simp [MonoidalCategory.tensorHom_def]
    | single j g =>
      have e := (sys).presentation_map (γ.picardReassociation hf) f g
      refine (congrArg (γ.forgetPieces hf).map e).trans ?_
      have t {d : G} {x y : ((sys).piece d).carrier} (r : x ⟶ y) :
          (γ.forgetPieces hf).map (((sys).tag d).map r) = (γ.component k C d).ι.map r :=
        OrthogonalSum.fold_map (D := fun i => γ.Component i) (fun i => (γ.component k C i).ι) r
      erw [t, t, t]
      rfl

/-- A faithful tensor comparison with the original category. -/
def forgetPiecesComparison :
    (A).Comparison (TensorReassociation.ofMonoidal C) (γ.forgetPieces hf) where
  μ _ _ := Iso.refl _
  natural f g := by
    exact (Category.comp_id _).trans ((γ.forgetPieces_map hf f g).symm.trans
      (Category.id_comp _).symm)
  assoc X Y Z := by
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ (γ.forgetPieces hf).map ((A).α X Y Z) =
      (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
    erw [γ.forgetPieces_associator, id_tensorHom_id, id_tensorHom_id, Category.id_comp,
      Category.id_comp, Category.id_comp, Category.comp_id]
    rfl

/-- The extracted balanced associators already satisfy the pentagon. -/
theorem picardPentagon (Z : (sys).Homogeneous) : (A).PentagonAt Z := by
  intro W X Y
  apply (γ.forgetPiecesComparison hf).pentagon
  change ((α_ _ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ (α_ _ _ _).hom) = _
  rw [tensorHom_id, id_tensorHom, pentagon]
  rfl

end CatLib.FusionGrading
