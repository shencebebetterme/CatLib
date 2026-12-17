/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 05:23:35 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligneExterior
public import CatLib.CategoryTheory.MonadAlgebraExtension
public import CatLib.TensorCategory.Module.InvertibleBimoduleCategory

/-! # Extending a balanced functor across algebra modules

For `B : {}_A C × N → E`, put `H(n) = B(A,n)`. Balancing and multiplication
give `t_n : H(A · n) → H(n)`. The induced functor on `{}_A N` sends
`(n,a)` to `coeq(t_n,H(a))`. The comparison with `B(L,n)` is induced by
the action map on `L`.
-/

@[expose] public section
noncomputable section
namespace CatLib.LeftActionModules
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {C N E : Type*} [Category* C] [Category* N] [Category* E]
  [MonoidalCategory C] [MonoidalLeftAction C N] {A : C} [MonObj A]
local notation "LMod" => LeftActionModules C A
attribute [local instance] rightAction
variable (B : BalancedBifunctor C (LeftActionModules C A) N E)
local notation "H" => (BalancedBifunctor.second B (regular A))

/-- The action on `L` gives `B(A,L · n) → B(L,n)` after balancing. -/
def actionComparison (L : LMod) (n : N) : (H).obj (L.A ⊙ₗ n) ⟶ B.toFunctor.obj (L,n) :=
  (B.balance (regular A) L.A n).inv ≫ B.toFunctor.map (actionMap A L ×ₘ 𝟙 n)

@[reassoc] theorem balance_actionComparison (L : LMod) (n : N) :
    (B.balance (regular A) L.A n).hom ≫ actionComparison B L n = B.toFunctor.map (actionMap A L ×ₘ 𝟙 n) :=
  (B.balance ..).hom_inv_id_assoc _

@[reassoc] theorem actionComparison_naturality {L L' : LMod} (f : L ⟶ L') {n n' : N} (g : n ⟶ n') :
    (H).map (f.f ⊙ₗₘ g) ≫ actionComparison B L' n' = actionComparison B L n ≫ B.toFunctor.map (f ×ₘ g) := by
  apply (cancel_epi (B.balance (regular A) L.A n).hom).mp
  have w := B.naturality (𝟙 (regular A)) f.f g
  rw [MonoidalRightAction.id_actionHom] at w
  change _ ≫ B.toFunctor.map (𝟙 _ ×ₘ _) ≫ _ = _
  rw [← reassoc_of% w, balance_actionComparison, balance_actionComparison_assoc, ← B.toFunctor.map_comp,
    ← B.toFunctor.map_comp]
  apply congrArg B.toFunctor.map
  apply CategoryTheory.Prod.hom_ext
  · exact actionMap_naturality A f
  · simp

@[reassoc] theorem actionComparison_transformation {B' : BalancedBifunctor C LMod N E} (a : B ⟶ B') (L : LMod) (n : N) :
    actionComparison B L n ≫ a.hom.app (L,n) =
      a.hom.app (regular A,L.A ⊙ₗ n) ≫ actionComparison B' L n := by
  apply (cancel_epi (B.balance (regular A) L.A n).hom).mp
  rw [balance_actionComparison_assoc, reassoc_of% a.comm, balance_actionComparison]
  exact a.hom.naturality (actionMap A L ×ₘ 𝟙 n)

/-- For the exterior bifunctor followed by `G`, the action comparison is the
image of the counit `Free(U(L · n)) → L · n` of the free module adjunction. -/
theorem actionComparison_postcompose (G : LeftActionModules N A ⥤ E) (L : LMod) (n : N) :
    actionComparison ((balancedExterior A).postcompose G) L n =
      G.map (Monad.FreeCoequalizer.π ((exterior A).obj (L,n))) := by
  change G.map (exteriorBalance A (regular A) L.A n).inv ≫ G.map ((exterior A).map (actionMap A L ×ₘ 𝟙 n)) = _
  rw [← G.map_comp]
  apply congrArg G.map
  apply Monad.Algebra.Hom.ext
  change (αₗ A L.A n).inv ≫ ((exterior A).map (actionMap A L ×ₘ 𝟙 n)).f = _
  rw [exterior_map, actionHom_id]
  rfl

/-- Multiplication in `A` induces the natural family `B(A,A · n) → B(A,n)`. -/
def multiplicationComparison : ((leftActionMonad N A : N ⥤ N) ⋙ H) ⟶ H where
  app n := actionComparison B (regular A) n
  naturality {n n'} g := by
    have w := actionComparison_naturality B (𝟙 (regular A)) g
    change (H).map (𝟙 A ⊙ₗₘ g) ≫ _ = _ at w
    rw [id_actionHom] at w
    exact w

/-- The comparison respects the balancing. On carriers the comparison between
the two arguments of `H` is `(L ⊗ x) · n ≅ L · (x · n)`. -/
@[reassoc] theorem actionComparison_balance (L : LMod) (x : C) (n : N) :
    actionComparison B (L ⊙ᵣ x) n ≫ (B.balance L x n).hom =
      (H).map (αₗ L.A x n).hom ≫ actionComparison B L (x ⊙ₗ n) := by
  apply (cancel_epi (B.balance (regular A) (L.A ⊗ x) n).hom).mp
  have w := B.associativity (regular A) L.A x n
  have nat := B.naturality (actionMap A L) (𝟙 x) (𝟙 n)
  rw [MonoidalRightAction.actionHom_id, id_actionHom, actionHomRight_id] at nat
  change _ ≫ _ ≫ _ = _ ≫ B.toFunctor.map (𝟙 _ ×ₘ _) ≫ _
  erw [balance_actionComparison_assoc B (L ⊙ᵣ x) n, ← reassoc_of% w, balance_actionComparison, ← nat,
    ← B.toFunctor.map_comp_assoc]
  rw [actionMap_tensor]
  congr 2
  apply CategoryTheory.Prod.hom_ext <;> simp

/-- The two arrows of the coequalizer for `L · n` agree after applying the
action of `L`. -/
theorem actionComparison_cofork (L : LMod) (n : N) :
    (multiplicationComparison B).app (L.A ⊙ₗ n) ≫ actionComparison B L n =
      (H).map ((exterior A).obj (L,n)).a ≫ actionComparison B L n := by
  apply (cancel_epi ((H).mapIso (αₗ A L.A n)).hom).mp
  change (H).map (αₗ A L.A n).hom ≫ actionComparison B (regular A) (L.A ⊙ₗ n) ≫ _ =
    (H).map (αₗ A L.A n).hom ≫ (H).map ((αₗ A L.A n).inv ≫ L.a ⊵ₗ n) ≫ _
  erw [← actionComparison_balance_assoc B (regular A) L.A n, balance_actionComparison, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_assoc]
  have nat := actionComparison_naturality B (actionMap A L) (𝟙 n)
  rw [actionHom_id] at nat
  exact nat.symm

/-- Applying a functor that preserves the free coequalizer in the first variable
shows that `B(L,n)` is the coequalizer computing the extension at `L · n`. -/
def actionComparisonIsColimit (L : LMod) (n : N) [PreservesColimitsOfShape WalkingParallelPair (B.first n)] :
    IsColimit (Cofork.ofπ (actionComparison B L n) (actionComparison_cofork B L n).symm) := by
  let K := B.first n
  let old := isColimitCoforkMapOfIsColimit K (Monad.FreeCoequalizer.condition L) (Monad.beckAlgebraCoequalizer L)
  let p := B.balance (regular A) L.A n
  let d := B.balance (regular A) (A ⊗ L.A) n
  let z := αₗ A L.A n
  refine Cofork.isColimitOfIsos _ old _ (d ≪≫ (H).mapIso z) p (Iso.refl _) ?_ ?_ ?_
  · have w := B.naturality (𝟙 (regular A)) L.a (𝟙 n)
    rw [MonoidalRightAction.id_actionHom, actionHom_id] at w
    change (d.hom ≫ (H).map z.hom) ≫ (H).map (z.inv ≫ L.a ⊵ₗ n) = _
    rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc]
    exact w.symm
  · have w := B.associativity (regular A) A L.A n
    have nat := B.naturality (actionMap A (regular A)) (𝟙 L.A) (𝟙 n)
    rw [MonoidalRightAction.actionHom_id, id_actionHom, actionHomRight_id] at nat
    change (d.hom ≫ B.toFunctor.map (𝟙 _ ×ₘ z.hom)) ≫ actionComparison B (regular A) (L.A ⊙ₗ n) = _
    erw [← w, Category.assoc, Category.assoc, balance_actionComparison B (regular A) (L.A ⊙ₗ n),
      ← nat, ← B.toFunctor.map_comp_assoc]
    congr 2
    apply CategoryTheory.Prod.hom_ext
    · apply Monad.Algebra.Hom.ext
      change (αᵣ (regular A) A L.A).hom.f ≫ MonObj.mul (X := A) ▷ L.A = _
      rw [rightAssoc_carrier]
      rfl
    · simp [K]
  · change p.inv ≫ B.toFunctor.map (Monad.FreeCoequalizer.π L ×ₘ 𝟙 n) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    rfl

variable [HasCoequalizers E]
/-- The extension of `B` evaluates a module by the balanced coequalizer of its action. -/
def liftBalanced : LeftActionModules N A ⥤ E :=
  MonadAlgebras.extension H (multiplicationComparison B)

variable [∀ n : N, PreservesColimitsOfShape WalkingParallelPair (B.first n)]

/-- The extension evaluated on an exterior product is canonically `B(L,n)`. -/
def liftComparisonApp (L : LMod) (n : N) :
    (liftBalanced B).obj ((exterior A).obj (L,n)) ≅ B.toFunctor.obj (L,n) :=
  (coequalizerIsCoequalizer _ _).coconePointUniqueUpToIso (actionComparisonIsColimit B L n)

@[reassoc] theorem quotient_liftComparison (L : LMod) (n : N) :
    MonadAlgebras.quotient H (multiplicationComparison B) ((exterior A).obj (L,n)) ≫
      (liftComparisonApp B L n).hom = actionComparison B L n :=
  (coequalizerIsCoequalizer _ _).comp_coconePointUniqueUpToIso_hom (actionComparisonIsColimit B L n) WalkingParallelPair.one

/-- A balanced functor right exact in the first variable is recovered from
its coequalizer extension, including its balancing morphisms. -/
def liftComparison : (balancedExterior A).postcompose (liftBalanced B) ≅ B := by
  let q := MonadAlgebras.quotient H (multiplicationComparison B)
  let e : ((balancedExterior A).toFunctor ⋙ liftBalanced B) ≅ B.toFunctor :=
    NatIso.ofComponents (fun p => liftComparisonApp B p.1 p.2) (by
      intro p p' f
      apply (cancel_epi (q ((exterior A).obj p))).mp
      change _ ≫ (liftBalanced B).map ((exterior A).map f) ≫ _ = _ ≫ _ ≫ _
      erw [MonadAlgebras.quotient_map_assoc, quotient_liftComparison, quotient_liftComparison_assoc]
      change (H).map (((exterior A).map (f.1 ×ₘ f.2)).f) ≫ _ = _
      rw [exterior_map]
      exact actionComparison_naturality B f.1 f.2)
  apply BalancedBifunctor.isoMk e
  intro L x n
  apply (cancel_epi (q ((exterior A).obj (L ⊙ᵣ x,n)))).mp
  change _ ≫ (liftBalanced B).map (exteriorBalance A L x n).hom ≫ (liftComparisonApp B L _).hom =
    _ ≫ (liftComparisonApp B (L ⊙ᵣ x) n).hom ≫ _
  erw [MonadAlgebras.quotient_map_assoc, quotient_liftComparison, quotient_liftComparison_assoc]
  exact (actionComparison_balance B L x n).symm

end CatLib.LeftActionModules
