module

public import CatLib.TensorCategory.Module.RelativeDeligneLift
public import CatLib.TensorCategory.Module.BimodulePresentation
public import CatLib.TensorCategory.Module.RightModuleActionLinear

/-! # The relative Deligne product with an algebra module category

The exterior action realizes `{}_A C ⊠_C N ≃ {}_A N`. Balanced transformations
extend uniquely through free algebra presentations. For `N = C_B` this is
the bimodule model of Douglas–Schommer-Pries–Snyder, *The balanced tensor
product of module categories*, Theorem 3.3 (arXiv:1406.4204).
-/

@[expose] public section
noncomputable section
namespace CatLib.LeftActionModules
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {C N E : Type*} [Category* C] [Category* N] [Category* E]
  [MonoidalCategory C] [MonoidalLeftAction C N] {A : C} [MonObj A]
attribute [local instance] rightAction
local notation "T" => leftActionMonad N A
variable {F G : LeftActionModules N A ⥤ E}
  (a : ((balancedExterior A).postcompose F) ⟶ ((balancedExterior A).postcompose G))

private theorem free_map {m n : N} (f : m ⟶ n) :
    (exterior A).map (𝟙 (regular A) ×ₘ f) = (T).free.map f := by
  apply Monad.Algebra.Hom.ext
  rw [exterior_map]
  exact id_actionHom A f

/-- Restriction of a balanced transformation to free modules is natural in the generators. -/
def onFree : (T).free ⋙ F ⟶ (T).free ⋙ G where
  app m := a.hom.app (regular A,m)
  naturality {m n} f := by
    have w := a.hom.naturality (𝟙 (regular A) ×ₘ f)
    change F.map ((exterior A).map _) ≫ _ = _ ≫ G.map ((exterior A).map _) at w
    rw [free_map] at w
    exact w

private theorem onFree_mul (n : N) :
    F.map (Monad.FreeCoequalizer.π ((T).free.obj n)) ≫ (onFree a).app n =
      (onFree a).app ((T).obj n) ≫ G.map (Monad.FreeCoequalizer.π ((T).free.obj n)) := by
  have w := actionComparison_transformation _ a (regular A) n
  rw [actionComparison_postcompose, actionComparison_postcompose] at w
  exact w

include a in
/-- A balanced transformation between restrictions has exactly one extension
through `{}_A N` whenever the source functor preserves coequalizers. -/
theorem existsUnique_extension [PreservesColimitsOfShape WalkingParallelPair F] :
    ∃! b : F ⟶ G, ((balancedExterior A).restrict E).map b = a := by
  let b := MonadAlgebras.extendFreeTransformation (onFree a) (onFree_mul a)
  have hb (n : N) : b.app ((T).free.obj n) = a.hom.app (regular A,n) :=
    MonadAlgebras.extendFreeTransformation_free _ _ n
  refine ⟨b, ?_, ?_⟩
  · apply BalancedBifunctor.Hom.ext
    ext p
    let P := (exterior A).obj p
    let π := Monad.FreeCoequalizer.π P
    let := MonadAlgebras.epi_map_freePresentation (F := F) P
    apply (cancel_epi (F.map π)).mp
    change F.map π ≫ b.app P = F.map π ≫ a.hom.app p
    rw [b.naturality π, hb]
    have w := actionComparison_transformation _ a p.1 p.2
    rw [actionComparison_postcompose, actionComparison_postcompose] at w
    exact w.symm
  · intro c hc
    ext m
    let π := Monad.FreeCoequalizer.π m
    let := MonadAlgebras.epi_map_freePresentation (F := F) m
    apply (cancel_epi (F.map π)).mp
    rw [b.naturality π, c.naturality π, hb]
    exact congrArg (fun z => z ≫ G.map π) (congrArg (fun t => t.hom.app (regular A,m.A)) hc)

section Linear
variable (k : Type*) [Field k] [Abelian C] [Abelian N] [Linear k C] [Linear k N]
  [MonoidalPreadditive C] [MonoidalLinear k C] [PreservesFiniteColimits (tensorLeft A)]
  [∀ X : C, (actionLeft N X).Additive] [∀ X : C, (actionLeft N X).Linear k]
  [∀ X : C, PreservesFiniteColimits (actionLeft N X)]
  [∀ n : N, (actionRight C n).Linear k] [∀ n : N, PreservesFiniteColimits (actionRight C n)]

instance regularActionAdditive : (actionLeft C A).Additive := inferInstanceAs (tensorLeft A).Additive
instance regularActionLinear : (actionLeft C A).Linear k := inferInstanceAs ((tensorLeft A).Linear k)
instance regularActionRightExact : PreservesFiniteColimits (actionLeft C A) := inferInstanceAs (PreservesFiniteColimits (tensorLeft A))

/-- The exterior action `(L,n) ↦ L · n` is right exact and linear separately
in `L` and `n` whenever the ambient action is. -/
theorem exterior_rightExactBilinear :
    rightExactBilinear k (LeftActionModules C A) N (LeftActionModules N A) (exterior A) := by
  let U := (leftActionMonad C A).forget
  let V := (T).forget
  constructor
  · intro n
    let K := (balancedExterior A).first n
    let e : U ⋙ actionRight C n ≅ K ⋙ V := NatIso.ofComponents (fun L => Iso.refl (L.A ⊙ₗ n)) (by
      intro L L' f
      change (f.f ⊵ₗ n) ≫ 𝟙 _ = 𝟙 _ ≫ ((exterior A).map (f ×ₘ 𝟙 n)).f
      rw [exterior_map, actionHom_id, Category.comp_id, Category.id_comp])
    let : PreservesFiniteColimits (K ⋙ V) := preservesFiniteColimits_of_natIso e
    let : (K ⋙ V).Linear k := Functor.linear_of_iso k e
    refine ⟨preservesFiniteColimits_of_reflects_of_preserves K V, ⟨fun f r => ?_⟩⟩
    apply V.map_injective
    exact ((K ⋙ V).map_smul r f).trans (V.map_smul r _).symm
  · intro L
    let K := (balancedExterior (N := N) A).second L
    let e : actionLeft N L.A ≅ K ⋙ V := NatIso.ofComponents (fun n => Iso.refl (L.A ⊙ₗ n)) (by
      intro n n' f
      change L.A ⊴ₗ f ≫ 𝟙 _ = 𝟙 _ ≫ ((exterior A).map (𝟙 L ×ₘ f)).f
      rw [exterior_map, Category.comp_id, Category.id_comp]
      exact (id_actionHom L.A f).symm)
    let : PreservesFiniteColimits (K ⋙ V) := preservesFiniteColimits_of_natIso e
    let : (K ⋙ V).Linear k := Functor.linear_of_iso k e
    refine ⟨preservesFiniteColimits_of_reflects_of_preserves K V, ⟨fun f r => ?_⟩⟩
    apply V.map_injective
    exact ((K ⋙ V).map_smul r f).trans (V.map_smul r _).symm

/-- The balanced action presents `{}_A C ⊠_C N ≃ {}_A N`, with the universal
property on both right-exact bilinear functors and balanced transformations. -/
def relativeDeligne : RelativeDeligneTensorProduct (C := C) (M := LeftActionModules C A) (N := N)
    (P := LeftActionModules N A) k where
  tensor := ⟨balancedExterior A, exterior_rightExactBilinear k⟩
  universal E _ _ _ := by
    let B := balancedExterior (N := N) A
    refine {faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩}
    · intro F G a b eq
      let : PreservesFiniteColimits F.obj := F.property.1
      have eq' : (B.restrict E).map a.hom = (B.restrict E).map b.hom :=
        congrArg ((rightExactBalanced C (LeftActionModules C A) N E k).ι.map) eq
      apply ObjectProperty.hom_ext
      exact (existsUnique_extension ((B.restrict E).map b.hom)).unique eq' rfl
    · intro F G a
      let : PreservesFiniteColimits F.obj := F.property.1
      obtain ⟨b,hb,_⟩ := existsUnique_extension (F := F.obj) (G := G.obj) a.hom
      exact ⟨ObjectProperty.homMk b, ObjectProperty.hom_ext _ hb⟩
    · intro S
      let H := S.obj.second (regular A)
      let : PreservesFiniteColimits H := (S.property.2 (regular A)).1
      let : H.Linear k := (S.property.2 (regular A)).2
      let (n : N) : PreservesFiniteColimits (S.obj.first n) := (S.property.1 n).1
      let K := liftBalanced S.obj
      let : PreservesFiniteColimits K :=
        ⟨fun J _ _ => inferInstanceAs (PreservesColimitsOfShape J (MonadAlgebras.extension H (multiplicationComparison S.obj)))⟩
      let : K.Linear k := inferInstanceAs ((MonadAlgebras.extension H (multiplicationComparison S.obj)).Linear k)
      exact ⟨⟨K, inferInstanceAs (PreservesFiniteColimits K), inferInstanceAs (K.Linear k)⟩,
        ⟨ObjectProperty.isoMk _ (liftComparison S.obj)⟩⟩
end Linear


section BimoduleModel
universe v u
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] (A B : Mon C)
attribute [local instance] rightAction

/-- The category of left `A`-actions on right `B`-modules presents
`{}_A C ⊠_C C_B`. Its exterior product acts on underlying objects by `(L,R) ↦ L ⊗ R`. -/
def relativeDeligneBimodules : RelativeDeligneTensorProduct (C := C) (M := LeftActionModules C A.X)
    (N := RightModules B.X) (P := LeftActionModules (RightModules B.X) A.X) k := relativeDeligne k

variable {P : Type (max u v)} [Category.{v} P] [Abelian P] [Linear k P]

/-- Any realization of the relative product of the two algebra module categories
is equivalent to the category of internal `(A,B)`-bimodules in `C`. -/
def bimoduleComparison (S : RelativeDeligneTensorProduct.{v,max u v} (C := C) (M := LeftActionModules C A.X)
    (N := RightModules B.X) (P := P) k) : P ≌ Bimod A B :=
  (S.comparison (relativeDeligneBimodules k A B)).trans (Bimodule.actionModuleEquivalence A B).symm
end BimoduleModel

end CatLib.LeftActionModules
