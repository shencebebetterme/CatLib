/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:07:22 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeInterchangeCoherence

/-! # The second factor acts by module endofunctors of the first action -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C B : Type*} [Category* C] [Category* B]
    [MonoidalCategory C] [MonoidalCategory B]
    {M N P : Type u} [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    [MonoidalRightAction C M] [MonoidalLeftAction C N]
    (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k)
    (F : B ⥤ DualModuleCategory Cᴹᵒᵖ M k) [F.Monoidal]
local notation "J" => T.tensor.obj.toFunctor
local notation "H" => RightExactModuleFunctor C N N k
local notation "G" => RightExactModuleFunctor Cᴹᵒᵖ M M k
local notation "R" => T.secondEnd
local notation "S" => T.firstEnd
open Functor.LaxMonoidal Functor.OplaxMonoidal

theorem cross_right (X : B) {Y Z : H} (a : Y ⟶ Z) (p : P) :
    letI := T.firstAction F
    (T.interchange F X Y).hom.app p ≫ ((R).map a).app (X ⊙ₗ p) =
      X ⊴ₗ ((R).map a).app p ≫ (T.interchange F X Z).hom.app p := by
  let := RestrictAction.action F M
  let := T.firstAction F
  refine NatTrans.congr_app (T.ext_of_rightExact
    (rightExactLinear_comp k P (T.second_rex Y) (T.first_rex F X))
    (rightExactLinear_comp k P (T.first_rex F X) (T.second_rex Z))
    (s := (T.interchange F X Y).hom ≫ Functor.whiskerLeft (actionLeft P X) ((R).map a))
    (t := Functor.whiskerRight ((R).map a) (actionLeft P X) ≫ (T.interchange F X Z).hom) ?_) p
  intro m n
  let q := (J).obj (m,n)
  change (T.interchange F X Y).hom.app q ≫ ((R).map a).app (X ⊙ₗ q) =
    X ⊴ₗ ((R).map a).app q ≫ (T.interchange F X Z).hom.app q
  unfold q
  apply (cancel_mono (((R).obj Z).map (T.firstPoint F X m n).hom)).mp
  apply (cancel_mono (T.secondIso Z (X ⊙ₗ m) n).hom).mp
  simp only [Category.assoc]
  rw [interchange_app,← NatTrans.naturality_assoc,second_map,
    ← Category.assoc (((R).obj Y).map (T.firstPoint F X m n).hom),
    ← Category.assoc ((T.interchange F X Y).hom.app _),interchange_app,Category.assoc,
    ← actionHomRight_comp_assoc,second_map,actionHomRight_comp,Category.assoc,
    firstPoint_right,actionHomRight_id]

def secondLift :
    letI := T.firstAction F
    H ⥤ RightExactModuleFunctor B P P k := by
  let := T.firstAction F
  exact {
    obj Y := ⟨{ toFunctor := (R).obj Y, linear := T.secondLinear F Y },T.second_rex Y⟩
    map a := ⟨⟨(R).map a,fun X p => T.cross_right F X a p⟩⟩
    map_id Y := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext ((R).map_id Y))
    map_comp a b := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext ((R).map_comp a b)) }

@[reassoc] theorem secondTensor_app (Y Z : H) (m : M) (n : N) :
    (μ (R) Y Z).app ((J).obj (m,n)) ≫ (T.secondIso (Y ⊗ Z) m n).hom =
    ((R).obj Z).map (T.secondIso Y m n).hom ≫
      (T.secondIso Z m (Y.obj.toFunctor.obj n)).hom := by
  let s := (λ_ (𝟙_ (G))).hom ×ₘ 𝟙 (Y ⊗ Z)
  change ((T.pairTensor T T (𝟙_ (G),Y) (𝟙_ (G),Z)).hom.app ((J).obj (m,n)) ≫
    ((T.pairProduct T).map s).app ((J).obj (m,n))) ≫
    (T.pairIso T (𝟙_ (G),Y ⊗ Z) m n).hom = _
  erw [Category.assoc,T.pairMap_app T s]
  change _ ≫ _ ≫ (J).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id,Category.comp_id]
  exact T.pairTensor_app T T (𝟙_ (G),Y) (𝟙_ (G),Z) m n

theorem secondUnit_app (m : M) (n : N) :
    (η (R)).app ((J).obj (m,n)) = (T.secondIso (𝟙_ (H)) m n).hom := by
  change ((T.pairProduct T).map (𝟙 (𝟙_ (G),𝟙_ (H)))).app ((J).obj (m,n)) ≫
    T.mapIdentity.hom.app ((J).obj (m,n)) = _
  erw [CategoryTheory.Functor.map_id,NatTrans.id_app,Category.id_comp,mapIdentity_app]
  rfl

theorem cross_one (X : B) (p : P) :
    letI := T.firstAction F
    (T.interchange F X (𝟙_ (H))).hom.app p ≫ (η (R)).app (X ⊙ₗ p) =
      X ⊴ₗ (η (R)).app p := by
  let := RestrictAction.action F M
  let := T.firstAction F
  refine NatTrans.congr_app (T.ext_of_rightExact
    (rightExactLinear_comp k P (T.second_rex (𝟙_ (H))) (T.first_rex F X))
    (T.first_rex F X)
    (s := (T.interchange F X (𝟙_ (H))).hom ≫ Functor.whiskerLeft (actionLeft P X) (η (R)))
    (t := Functor.whiskerRight (η (R)) (actionLeft P X)) ?_) p
  intro m n
  let q := (J).obj (m,n)
  change (T.interchange F X (𝟙_ (H))).hom.app q ≫ (η (R)).app (X ⊙ₗ q) =
    X ⊴ₗ (η (R)).app q
  unfold q
  apply (cancel_mono (T.firstPoint F X m n).hom).mp
  rw [Category.assoc,secondUnit_app]
  have e := (η (R)).naturality (T.firstPoint F X m n).hom
  change ((R).obj _).map _ ≫ _ = _ ≫ (T.firstPoint F X m n).hom at e
  rw [← e,secondUnit_app]
  exact T.interchange_app F X (𝟙_ (H)) m n

theorem cross_pair (X : B) (Y Z : H) (p : P) :
    letI := T.firstAction F
    (T.interchange F X Z).hom.app (((R).obj Y).obj p) ≫
      ((R).obj Z).map ((T.interchange F X Y).hom.app p) ≫ (μ (R) Y Z).app (X ⊙ₗ p) =
      X ⊴ₗ (μ (R) Y Z).app p ≫ (T.interchange F X (Y ⊗ Z)).hom.app p := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let U := (R).obj Y
  let V := (R).obj Z
  let b := μ (R) Y Z
  refine NatTrans.congr_app (T.ext_of_rightExact
    (rightExactLinear_comp k P (rightExactLinear_comp k P (T.second_rex Y) (T.second_rex Z))
      (T.first_rex F X))
    (rightExactLinear_comp k P (T.first_rex F X) (T.second_rex (Y ⊗ Z)))
    (s := Functor.whiskerLeft U (T.interchange F X Z).hom ≫
      Functor.whiskerRight (T.interchange F X Y).hom V ≫ Functor.whiskerLeft (actionLeft P X) b)
    (t := Functor.whiskerRight b (actionLeft P X) ≫ (T.interchange F X (Y ⊗ Z)).hom) ?_) p
  intro m n
  let q := (J).obj (m,n)
  change (T.interchange F X Z).hom.app (U.obj q) ≫
      V.map ((T.interchange F X Y).hom.app q) ≫ b.app (X ⊙ₗ q) =
    X ⊴ₗ b.app q ≫ (T.interchange F X (Y ⊗ Z)).hom.app q
  unfold q b U V
  apply (cancel_mono (((R).obj (Y ⊗ Z)).map (T.firstPoint F X m n).hom)).mp
  apply (cancel_mono (T.secondIso (Y ⊗ Z) (X ⊙ₗ m) n).hom).mp
  simp only [Category.assoc]
  rw [interchange_app,← NatTrans.naturality_assoc,secondTensor_app,
    ← actionHomRight_comp_assoc,secondTensor_app,actionHomRight_comp]
  change _ ≫ ((R).obj Z).map _ ≫ ((R).obj Z).map (((R).obj Y).map _) ≫ _ = _
  rw [← ((R).obj Z).map_comp_assoc,← ((R).obj Z).map_comp_assoc,
    Category.assoc,interchange_app,CategoryTheory.Functor.map_comp,
    Category.assoc,← Category.assoc ((T.interchange F X Z).hom.app _),
    ← cross_nat,Category.assoc,interchange_app,Category.assoc]
  rfl

@[instance_reducible] def secondMonoidal :
    letI := T.firstAction F
    (T.secondLift F).Monoidal := by
  let := T.firstAction F
  let L := T.secondLift F
  let one : (L.obj (𝟙_ (H))).obj.toFunctor ≅
      (𝟙_ (RightExactModuleFunctor B P P k)).obj.toFunctor :=
    (Functor.Monoidal.εIso (R)).symm
  have u : IsModuleNatTrans B one.hom := by
    intro X p
    exact (T.cross_one F X p).trans (Category.comp_id _).symm
  let mul (Y Z : H) : (L.obj Y ⊗ L.obj Z).obj.toFunctor ≅ (L.obj (Y ⊗ Z)).obj.toFunctor :=
    Functor.Monoidal.μIso (R) Y Z
  have h (Y Z : H) : IsModuleNatTrans B (mul Y Z).hom := by
    intro X p
    exact (Category.assoc _ _ _).trans (T.cross_pair F X Y Z p)
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := (ObjectProperty.isoMk _ (ModuleFunctor.isoMk one u (u.inv one))).symm
    μIso := fun Y Z => ObjectProperty.isoMk _ (ModuleFunctor.isoMk (mul Y Z) (h Y Z)
      ((h Y Z).inv (mul Y Z)))
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  · intro Y Z f W
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact μ_natural_left (R) f W
  · intro Y Z W f
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact μ_natural_right (R) W f
  · intro X Y Z
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact Functor.LaxMonoidal.associativity (R) X Y Z
  · intro X
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact Functor.LaxMonoidal.left_unitality (R) X
  · intro X
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact Functor.LaxMonoidal.right_unitality (R) X

end CatLib.RelativeDeligneTensorProduct
