/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 09:45:39 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligneTransport

/-! # Module functors on relative Deligne products

For module functors `F : M → M'` and `G : N → N'`, the exterior product
of their values has a balancing obtained from both lineators. If the
functors are right exact and linear, it extends to
`F ⊠_C G : M ⊠_C N → M' ⊠_C N'` by the universal property.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {C M N N' E : Type*} [Category* C] [Category* M] [Category* N] [Category* N'] [Category* E]
  [MonoidalCategory C] [MonoidalRightAction C M] [MonoidalLeftAction C N] [MonoidalLeftAction C N']

/-- An equivariant transformation commutes with the inverse lineators
`F(X·n) → X·F(n)`. -/
@[reassoc] theorem ModuleFunctor.Hom.comm_colineator {F G : ModuleFunctor C N N'} (a : F ⟶ G) (x : C) (n : N) :
    Functor.OplaxLeftLinear.δₗ F.toFunctor x n ≫ x ⊴ₗ a.hom.app n =
      a.hom.app (x ⊙ₗ n) ≫ Functor.OplaxLeftLinear.δₗ G.toFunctor x n := by
  apply (cancel_epi (μₗ F.toFunctor x n)).mp
  rw [Functor.LeftLinear.μₗ_comp_δₗ_assoc, reassoc_of% a.comm x n,
    Functor.LeftLinear.μₗ_comp_δₗ, Category.comp_id]

namespace BalancedBifunctor
variable (G : ModuleFunctor C N N') (B : BalancedBifunctor C M N' E)
local notation "J" => G.toFunctor

private theorem lineator_naturality {x x' : C} {n n' : N} (g : x ⟶ x') (h : n ⟶ n') :
    (g ⊙ₗₘ (J).map h) ≫ μₗ J x' n' = μₗ J x n ≫ (J).map (g ⊙ₗₘ h) := by
  rw [actionHom_def, actionHom_def, Functor.map_comp, Category.assoc,
    μₗ_naturality_right, μₗ_naturality_left_assoc]

/-- Restrict in the left module variable. The comparison goes from
`B(m·X,Gn)` through `B(m,X·Gn)` to `B(m,G(X·n))`. -/
def pullLeft : BalancedBifunctor C M N E where
  toFunctor := (𝟭 M).prod J ⋙ B.toFunctor
  balance m x n := B.balance m x ((J).obj n) ≪≫
    B.toFunctor.mapIso ((Iso.refl m).prod (Functor.LeftLinear.μₗIso J x n))
  naturality f g h := by
    change B.toFunctor.map ((f ⊙ᵣₘ g) ×ₘ (J).map h) ≫ _ ≫ B.toFunctor.map (𝟙 _ ×ₘ _) =
      (_ ≫ B.toFunctor.map (𝟙 _ ×ₘ _)) ≫ B.toFunctor.map (f ×ₘ (J).map (g ⊙ₗₘ h))
    rw [reassoc_of% B.naturality f g ((J).map h), Category.assoc, ← B.toFunctor.map_comp, ← B.toFunctor.map_comp]
    congr 2
    apply CategoryTheory.Prod.hom_ext
    · simp
    · exact lineator_naturality G g h
  associativity m x y n := by
    let F := B.toFunctor
    have w := B.naturality (𝟙 m) (𝟙 x) (μₗ J y n)
    simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft, id_actionHom] at w
    change F.map ((αᵣ m x y).hom ×ₘ (J).map (𝟙 _)) ≫
      (_ ≫ F.map (𝟙 _ ×ₘ μₗ J y n)) ≫ _ ≫ F.map (𝟙 _ ×ₘ μₗ J x _) =
      (_ ≫ F.map (𝟙 _ ×ₘ μₗ J (x ⊗ y) n)) ≫ F.map (𝟙 _ ×ₘ (J).map (αₗ x y n).hom)
    rw [(J).map_id]
    simp only [Category.assoc]
    erw [reassoc_of% w, reassoc_of% B.associativity]
    dsimp only [F]
    simp only [← B.toFunctor.map_comp]
    congr 2
    apply CategoryTheory.Prod.hom_ext
    · simp
    · exact (μₗ_associativity J x y n).symm
  unit m n := by
    change (_ ≫ B.toFunctor.map (𝟙 m ×ₘ μₗ J _ n)) ≫
      B.toFunctor.map (𝟙 m ×ₘ (J).map (λₗ[C] n).hom) =
      B.toFunctor.map ((ρᵣ[C] m).hom ×ₘ (J).map (𝟙 n))
    rw [(J).map_id, Category.assoc, ← B.toFunctor.map_comp, ← B.unit m ((J).obj n)]
    congr 2
    apply CategoryTheory.Prod.hom_ext
    · simp
    · exact (μₗ_unitality J n).symm

variable (k : Type*) [Field k] [Abelian M] [Abelian N] [Abelian N'] [Abelian E]
  [Linear k M] [Linear k N] [Linear k N'] [Linear k E]

/-- The two restrictions of `B(m,Gn)` are `B(−,Gn)` and `G ⋙ B(m,−)`,
so a right-exact linear module functor preserves separate right exactness. -/
theorem pullLeft_rightExact (hG : rightExactLinear k N N' J)
    (B : RightExactBalancedFunctor C M N' E k) : rightExactBalanced C M N E k (pullLeft G B.obj) := by
  constructor
  · intro n
    let K := Prod.sectL M ((J).obj n) ⋙ B.obj.toFunctor
    let i : K ≅ Prod.sectL M n ⋙ (pullLeft G B.obj).toFunctor :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro m m' f
        change B.obj.toFunctor.map (f ×ₘ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ B.obj.toFunctor.map (f ×ₘ (J).map (𝟙 _))
        simp)
    let : PreservesFiniteColimits K := (B.property.1 ((J).obj n)).1
    let : K.Linear k := (B.property.1 ((J).obj n)).2
    exact ⟨preservesFiniteColimits_of_natIso i, Functor.linear_of_iso k i⟩
  · intro m
    exact rightExactLinear_comp k E (F := J) (G := Prod.sectR m N' ⋙ B.obj.toFunctor) hG (B.property.2 m)
end BalancedBifunctor

namespace RelativeDeligneTensorProduct
universe v u
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
variable {M' P : Type*} {Q : Type u} [Category* M'] [Category* P] [Category.{v} Q] [MonoidalRightAction C M']
  {k : Type*} [Field k] [Abelian M] [Abelian N] [Abelian M'] [Abelian N'] [Abelian P] [Abelian Q]
  [Linear k M] [Linear k N] [Linear k M'] [Linear k N'] [Linear k P] [Linear k Q]
  (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k)
  (S : RelativeDeligneTensorProduct (C := C) (M := M') (N := N') (P := Q) k)
  (F : RightExactModuleFunctor Cᴹᵒᵖ M M' k) (G : RightExactModuleFunctor C N N' k)

/-- The separately right-exact functor `(m,n) ↦ Fm ⊠ Gn` balances through
the right colineator of `F` and the left lineator of `G`. -/
def mapExterior : RightExactBalancedFunctor C M N Q k :=
  let B := (BalancedBifunctor.restrictRightExact k F.obj F.property).obj S.tensor
  ⟨BalancedBifunctor.pullLeft G.obj B.obj, BalancedBifunctor.pullLeft_rightExact G.obj k G.property B⟩

/-- A pair of right-exact module functors induces `F ⊠_C G` on the relative products. -/
def mapModuleFunctors : RightExactLinearFunctor k P Q := T.lift (S.mapExterior F G)

/-- The comparison `(F ⊠_C G)(m ⊠ n) ≅ Fm ⊠ Gn` is natural and balanced. -/
def mapModuleFunctorsIso : T.tensor.obj.postcompose (T.mapModuleFunctors S F G).obj ≅ (S.mapExterior F G).obj :=
  T.liftIso (S.mapExterior F G)

/-- Evaluate `F ⊠_C G` on the exterior product of two given objects. -/
def mapModuleFunctorsApp (m : M) (n : N) :
    (T.mapModuleFunctors S F G).obj.obj (T.tensor.obj.toFunctor.obj (m,n)) ≅
    S.tensor.obj.toFunctor.obj (F.obj.toFunctor.obj m,G.obj.toFunctor.obj n) :=
  (BalancedBifunctor.forget.mapIso (T.mapModuleFunctorsIso S F G)).app (m,n)

open Functor.OplaxLeftLinear

theorem mapExterior_balance (m : M) (x : C) (n : N) :
    ((S.mapExterior F G).obj.balance m x n).hom =
      S.tensor.obj.toFunctor.map (δₗ F.obj.toFunctor (mop x) m ×ₘ 𝟙 _) ≫
      (S.tensor.obj.balance (F.obj.toFunctor.obj m) x (G.obj.toFunctor.obj n)).hom ≫
      S.tensor.obj.toFunctor.map (𝟙 _ ×ₘ μₗ G.obj.toFunctor x n) := by
  change (_ ≫ _) ≫ S.tensor.obj.toFunctor.map (F.obj.toFunctor.map (𝟙 m) ×ₘ _) = _
  rw [F.obj.toFunctor.map_id, Category.assoc]
  rfl

/-- Two module transformations act on exterior products by
`(m,n) ↦ S(α_m,β_n)`. Their two equivariance squares give balancedness. -/
def mapExteriorHom {F F' : RightExactModuleFunctor Cᴹᵒᵖ M M' k} {G G' : RightExactModuleFunctor C N N' k}
    (a : F ⟶ F') (b : G ⟶ G') : S.mapExterior F G ⟶ S.mapExterior F' G' := by
  let B := S.tensor.obj
  let A := a.hom.hom
  let L := b.hom.hom
  refine ObjectProperty.homMk {hom := ?_, comm := ?_}
  · refine {app := fun p => B.toFunctor.map (A.app p.1 ×ₘ L.app p.2), naturality := ?_}
    intro p q h
    change B.toFunctor.map (F.obj.toFunctor.map h.1 ×ₘ G.obj.toFunctor.map h.2) ≫ _ =
      _ ≫ B.toFunctor.map (F'.obj.toFunctor.map h.1 ×ₘ G'.obj.toFunctor.map h.2)
    rw [← B.toFunctor.map_comp, ← B.toFunctor.map_comp]
    apply congrArg B.toFunctor.map
    exact CategoryTheory.Prod.hom_ext (A.naturality h.1) (L.naturality h.2)
  · intro m x n
    rw [mapExterior_balance, mapExterior_balance]
    change (B.toFunctor.map _ ≫ _ ≫ B.toFunctor.map _) ≫ B.toFunctor.map (A.app m ×ₘ L.app (x ⊙ₗ n)) =
      B.toFunctor.map (A.app (m ⊙ᵣ x) ×ₘ L.app n) ≫ B.toFunctor.map _ ≫ _ ≫ B.toFunctor.map _
    let g := F'.obj.toFunctor
    let j := G'.obj.toFunctor
    have h₁ :
        (𝟙 _ ×ₘ μₗ G.obj.toFunctor x n) ≫ (A.app m ×ₘ L.app (x ⊙ₗ n)) =
        (A.app m ×ₘ x ⊴ₗ L.app n) ≫ (𝟙 _ ×ₘ μₗ j x n) := by
      apply CategoryTheory.Prod.hom_ext
      · simp
      · exact b.hom.comm x n
    have h₂ : (δₗ F.obj.toFunctor (mop x) m ×ₘ 𝟙 _) ≫ (A.app m ⊵ᵣ x ×ₘ L.app n) =
        (A.app (m ⊙ᵣ x) ×ₘ L.app n) ≫ (δₗ g (mop x) m ×ₘ 𝟙 _) := by
      apply CategoryTheory.Prod.hom_ext
      · exact a.hom.comm_colineator (mop x) m
      · simp
    have w := B.naturality (A.app m) (𝟙 x) (L.app n)
    simp only [MonoidalRightAction.actionHom_id, id_actionHom] at w
    rw [Category.assoc, Category.assoc, ← B.toFunctor.map_comp, h₁, B.toFunctor.map_comp]
    erw [← reassoc_of% w, ← B.toFunctor.map_comp_assoc, h₂, B.toFunctor.map_comp, Category.assoc]

/-- Relative tensor is functorial on pairs of right-exact module functors and
pairs of equivariant natural transformations. -/
def moduleFunctorProduct :
    RightExactModuleFunctor Cᴹᵒᵖ M M' k × RightExactModuleFunctor C N N' k ⥤ RightExactLinearFunctor k P Q := by
  let H : RightExactModuleFunctor Cᴹᵒᵖ M M' k × RightExactModuleFunctor C N N' k ⥤
      RightExactBalancedFunctor C M N Q k := {
    obj p := S.mapExterior p.1 p.2
    map a := S.mapExteriorHom a.1 a.2
    map_id p := by
      apply ObjectProperty.hom_ext
      apply BalancedBifunctor.Hom.ext
      ext q
      change S.tensor.obj.toFunctor.map (𝟙 _ ×ₘ 𝟙 _) = 𝟙 _
      exact S.tensor.obj.toFunctor.map_id _
    map_comp a b := by
      apply ObjectProperty.hom_ext
      apply BalancedBifunctor.Hom.ext
      ext q
      exact S.tensor.obj.toFunctor.map_comp
        (a.1.hom.hom.app q.1 ×ₘ a.2.hom.hom.app q.2)
        (b.1.hom.hom.app q.1 ×ₘ b.2.hom.hom.app q.2) }
  let := T.universal Q
  exact H ⋙ (relativeDeligneRestriction Q k T.tensor).asEquivalence.inverse

/-- On an exterior object the transformation `α ⊠_C β` is the exterior
product of its components, via the two canonical comparison isomorphisms. -/
theorem moduleFunctorProduct_map_app
    {F F' : RightExactModuleFunctor Cᴹᵒᵖ M M' k} {G G' : RightExactModuleFunctor C N N' k}
    (a : F ⟶ F') (b : G ⟶ G') (m : M) (n : N) :
    ((T.moduleFunctorProduct S).map (a ×ₘ b)).hom.app (T.tensor.obj.toFunctor.obj (m,n)) ≫
      (T.mapModuleFunctorsApp S F' G' m n).hom =
    (T.mapModuleFunctorsApp S F G m n).hom ≫ S.tensor.obj.toFunctor.map (a.hom.hom.app m ×ₘ b.hom.hom.app n) := by
  let := T.universal Q
  let e := (relativeDeligneRestriction Q k T.tensor).asEquivalence
  exact congrArg (fun f => ((rightExactBalanced C M N Q k).ι.map f).hom.app (m,n))
    (e.counitIso.hom.naturality (S.mapExteriorHom a b))

end RelativeDeligneTensorProduct
end CatLib
