/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:58:13 +08:00
-/
module

public import CatLib.TensorCategory.Module.TripleCrossing

/-!
# The right lineator of a comparison on pure triples

Transport the right action along the comparison `J(V(U(m,n),p)) ≅ S(m,W(n,p))`.
The resulting maps are natural in all three arguments. Each internal
balancing is an additional arrow for this naturality square.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor.TripleRight
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {C D E K M N P L R X Y : Type*} [Category* C] [Category* D] [Category* E] [Category* K]
    [Category* M] [Category* N] [Category* P] [Category* L] [Category* R] [Category* X] [Category* Y]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory K]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction E P] [MonoidalRightAction K P]
    [MonoidalLeftAction C L] [MonoidalRightAction E L]
    [MonoidalLeftAction D R] [MonoidalRightAction K R]
    [MonoidalLeftAction C X] [MonoidalRightAction K X]
    [MonoidalLeftAction C Y] [MonoidalRightAction K Y]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory E K P]
    [BimoduleCategory C E L] [BimoduleCategory D K R] [BimoduleCategory C K X] [BimoduleCategory C K Y]
    {U : BalancedBifunctor D M N L} {V : BalancedBifunctor E L P X}
    {W : BalancedBifunctor E N P R} {S : BalancedBifunctor D M R Y}
open MonoidalOpposite MonoidalRightAction Functor.LaxLeftLinear Functor.LaxRightLinear
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
local notation "mn" m:max n:max => U.toFunctor.obj (m,n)
local notation "np" n:max p:max => W.toFunctor.obj (n,p)
local notation "lhsT" => U.tripleLeft V
local notation "rhs" => W.tripleRight S
local notation "leftObj" i:max => CategoryTheory.Functor.obj (U.tripleLeft V) i
local notation "rightObj" i:max => CategoryTheory.Functor.obj (W.tripleRight S) i
variable (u : U.OuterActions C E) (v : V.OuterActions C K)
    (w : W.OuterActions D K) (s : S.OuterActions C K)
    (J : X ⥤ Y) (α : U.tripleLeft V ⋙ J ≅ W.tripleRight S) (A : K)

local notation "sh" i:max => (_root_.Prod.fst i, _root_.Prod.fst (_root_.Prod.snd i),
  _root_.Prod.snd (_root_.Prod.snd i) ⊙ᵣ A)
local notation "jet" i:max => v.rightIso (mn (_root_.Prod.fst i)
  (_root_.Prod.fst (_root_.Prod.snd i))) (_root_.Prod.snd (_root_.Prod.snd i)) A
local notation "pairR" i:max => s.rightIso (_root_.Prod.fst i)
  (np (_root_.Prod.fst (_root_.Prod.snd i)) (_root_.Prod.snd (_root_.Prod.snd i))) A
local notation "pairW" i:max => CategoryTheory.Functor.mapIso (S.second (_root_.Prod.fst i))
  (w.rightIso (_root_.Prod.fst (_root_.Prod.snd i)) (_root_.Prod.snd (_root_.Prod.snd i)) A)

/-- Transport the outer right action through the comparison of triple products. -/
def lineator (i : M × N × P) :
    J.obj (leftObj i) ⊙ᵣ A ≅ J.obj ((leftObj i) ⊙ᵣ A) :=
  (actionRight Y A).mapIso (α.app i) ≪≫ pairR i ≪≫ pairW i ≪≫ (α.app (sh i)).symm ≪≫
    (J.mapIso (jet i)).symm

local notation "μ" i:max => lineator v w s J α A i

@[reassoc] theorem lineator_eq (i : M × N × P) :
    (μ i).hom ≫ J.map (jet i).hom ≫ α.hom.app (sh i) =
      α.hom.app i ⊵ᵣ A ≫ (pairR i).hom ≫ (pairW i).hom := by
  simp only [lineator, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
    Iso.app_hom, Iso.app_inv, Category.assoc, ← Functor.map_comp_assoc J, Iso.inv_hom_id,
    J.map_id, Category.id_comp, Iso.inv_hom_id_app]
  erw [Category.comp_id]
  rfl

theorem naturality_of_shift {i j : M × N × P}
    (f : leftObj i ⟶ leftObj j) (g : rightObj i ⟶ rightObj j)
    (f' : leftObj (sh i) ⟶ leftObj (sh j)) (g' : rightObj (sh i) ⟶ rightObj (sh j))
    (h : J.map f ≫ α.hom.app j = α.hom.app i ≫ g)
    (h' : J.map f' ≫ α.hom.app (sh j) = α.hom.app (sh i) ≫ g')
    (l : f ⊵ᵣ A ≫ (jet j).hom = (jet i).hom ≫ f')
    (r : g ⊵ᵣ A ≫ (pairR j).hom ≫ (pairW j).hom =
      (pairR i).hom ≫ (pairW i).hom ≫ g') :
    J.map f ⊵ᵣ A ≫ (μ j).hom = (μ i).hom ≫ J.map (f ⊵ᵣ A) := by
  apply (cancel_mono (J.map (jet j).hom ≫ α.hom.app (sh j))).mp
  rw [Category.assoc, Category.assoc (μ i).hom, lineator_eq, ← Functor.map_comp_assoc J, l,
    J.map_comp, Category.assoc (J.map (jet i).hom), h', lineator_eq_assoc, ← comp_actionHomLeft_assoc,
    h, comp_actionHomLeft, Category.assoc, r]

/-- Ordinary naturality on the threefold product of categories. -/
theorem naturality {i j : M × N × P} (f : i ⟶ j) :
    J.map ((lhsT).map f) ⊵ᵣ A ≫ (μ j).hom = (μ i).hom ≫ J.map ((lhsT).map f ⊵ᵣ A) := by
  let f' : sh i ⟶ sh j := f.1 ×ₘ (f.2.1 ×ₘ (f.2.2 ⊵ᵣ A))
  refine naturality_of_shift v w s J α A _ ((rhs).map f) ((lhsT).map f') ((rhs).map f')
    (α.hom.naturality f) (α.hom.naturality f') ?_ ?_
  · exact v.right_map (U.toFunctor.map (f.1 ×ₘ f.2.1)) f.2.2 A
  · have t := s.right_map f.1 (W.toFunctor.map (f.2.1 ×ₘ f.2.2)) A
    erw [reassoc_of% t, Functor.mapIso_hom, Functor.mapIso_hom]
    apply congrArg ((s.rightIso i.1 (np i.2.1 i.2.2) A).hom ≫ ·)
    change S.toFunctor.map (f.1 ×ₘ (W.toFunctor.map (f.2.1 ×ₘ f.2.2) ⊵ᵣ A)) ≫
        S.toFunctor.map (𝟙 _ ×ₘ (w.rightIso j.2.1 j.2.2 A).hom) =
      S.toFunctor.map (𝟙 _ ×ₘ (w.rightIso i.2.1 i.2.2 A).hom) ≫
        S.toFunctor.map (f.1 ×ₘ W.toFunctor.map (f.2.1 ×ₘ (f.2.2 ⊵ᵣ A)))
    rw [← S.toFunctor.map_comp, ← S.toFunctor.map_comp]
    exact congrArg S.toFunctor.map (CategoryTheory.Prod.hom_ext (by simp)
      (w.right_map f.2.1 f.2.2 A))

end CatLib.BalancedBifunctor.TripleRight
