/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:55:18 +08:00
-/
module

public import CatLib.TensorCategory.Module.OuterContractions
public import CatLib.TensorCategory.Module.CentralTranslationTensor

/-!
# Central translations through a balanced bifunctor

Given `χ_Z(m) : Z · m ≅ m · F(Z)` and `ψ_Y(n) : Y · n ≅ n · G(Y)`,
the composite on `B(m,n)` is the contraction through `F(Z)` with legs
`χ_Z(m)` and `ψ_{F(Z)}(n)`. It respects the balancing because the two
crossings with a middle object are inverse to each other.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor.OuterActions
open CategoryTheory MonoidalCategory MonoidalRightAction Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

variable {C D E M N P : Type*} [Category* C] [Category* D] [Category* E]
    [Category* M] [Category* N] [Category* P]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [MonoidalRightAction E N] [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
    {B : BalancedBifunctor D M N P} (A : B.OuterActions C E)
    {F : Center C ⥤ Center D} [F.Monoidal] {G : Center D ⥤ Center E} [G.Monoidal]
    (e : CentralTranslationComparison M (F ⋙ CenterOpposite.functor D))
    (h : CentralTranslationComparison N (G ⋙ CenterOpposite.functor E))
    (Z : Center C)
local notation "z" => Sigma.fst (F.obj Z)
local notation "w" => Sigma.fst (G.obj (F.obj Z))

/-- On a pure tensor `B(m,n)`, move `Z` past `m`, use the balancing at
`F(Z)`, and move `F(Z)` past `n`. -/
def centralIso (m : M) (n : N) : Z.1 ⊙ₗ B.toFunctor.obj (m,n) ≅ B.toFunctor.obj (m,n) ⊙ᵣ w :=
  A.leftIso Z.1 m n ≪≫ (B.first n).mapIso (e.iso Z m) ≪≫ B.balance m z n ≪≫
    (B.second m).mapIso (h.iso (F.obj Z) n) ≪≫ (A.rightIso m n w).symm

@[reassoc] theorem centralIso_right (m : M) (n : N) :
    (A.centralIso e h Z m n).hom ≫ (A.rightIso m n w).hom =
      (A.leftIso Z.1 m n).hom ≫ B.contract z (e.iso Z m).hom (h.iso (F.obj Z) n).hom := by
  simp only [centralIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

@[reassoc] theorem left_map {m p : M} {n q : N} (a : m ⟶ p) (b : n ⟶ q) (X : C) :
    X ⊴ₗ B.toFunctor.map (a ×ₘ b) ≫ (A.leftIso X p q).hom =
      (A.leftIso X m n).hom ≫ B.toFunctor.map ((X ⊴ₗ a) ×ₘ b) := by
  let := A.leftLinear n
  have fac {m p : M} (f : m ⟶ p) :
      B.toFunctor.map (f ×ₘ b) = (B.first n).map f ≫ (B.second p).map b := by
    change _ = B.toFunctor.map (f ×ₘ 𝟙 n) ≫ B.toFunctor.map (𝟙 p ×ₘ b)
    simp [← B.toFunctor.map_comp]
  rw [fac, fac, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  erw [A.left_naturality, μₗ_naturality_right_assoc]
  rfl

@[reassoc] theorem right_map {m p : M} {n q : N} (a : m ⟶ p) (b : n ⟶ q) (Y : E) :
    B.toFunctor.map (a ×ₘ b) ⊵ᵣ Y ≫ (A.rightIso p q Y).hom =
      (A.rightIso m n Y).hom ≫ B.toFunctor.map (a ×ₘ (b ⊵ᵣ Y)) := by
  let := A.rightLinear p
  have fac {n q : N} (f : n ⟶ q) :
      B.toFunctor.map (a ×ₘ f) = (B.first n).map a ≫ (B.second p).map f := by
    change _ = B.toFunctor.map (a ×ₘ 𝟙 n) ≫ B.toFunctor.map (𝟙 p ×ₘ f)
    simp [← B.toFunctor.map_comp]
  rw [fac, fac, comp_actionHomLeft, Category.assoc]
  erw [μᵣ_naturality_left _ b Y, reassoc_of% A.right_naturality]
  rfl

@[reassoc] theorem centralIso_naturality {m p : M} {n q : N} (a : m ⟶ p) (b : n ⟶ q) :
    Z.1 ⊴ₗ B.toFunctor.map (a ×ₘ b) ≫ (A.centralIso e h Z p q).hom =
      (A.centralIso e h Z m n).hom ≫ B.toFunctor.map (a ×ₘ b) ⊵ᵣ w := by
  apply (cancel_mono (A.rightIso p q w).hom).mp
  rw [Category.assoc, Category.assoc, centralIso_right, right_map, centralIso_right_assoc,
    left_map_assoc, map_contract, contract_map]
  erw [e.naturality Z a, h.naturality (F.obj Z) b]
  rfl


@[reassoc] theorem left_balance (m : M) (d : D) (n : N) (X : C) :
    X ⊴ₗ (B.balance m d n).hom ≫ (A.leftIso X m (d ⊙ₗ n)).hom =
      (A.leftIso X (m ⊙ᵣ d) n).hom ≫
        B.contract d (μₗ (actionRight M d) X m) (𝟙 (d ⊙ₗ n)) := by
  erw [contract_eq, CategoryTheory.Functor.map_id, Category.comp_id]
  exact (A.balance_left X m d n).symm

@[reassoc] theorem right_balance (m : M) (d : D) (n : N) (Y : E) :
    (B.balance m d n).hom ⊵ᵣ Y ≫ (A.rightIso m (d ⊙ₗ n) Y).hom =
      (A.rightIso (m ⊙ᵣ d) n Y).hom ≫
        B.contract d (𝟙 (m ⊙ᵣ d)) (μₗ (actionRight N Y) d n) := by
  rw [contract_eq, CategoryTheory.Functor.map_id, Category.id_comp]
  exact (A.balance_right m d n Y).symm

/-- The two contractions agree by dinaturality with respect to `β_{F(Z)}(d)`. -/
theorem centralIso_balanced (m : M) (d : D) (n : N) :
    Z.1 ⊴ₗ (B.balance m d n).hom ≫ (A.centralIso e h Z m (d ⊙ₗ n)).hom =
      (A.centralIso e h Z (m ⊙ᵣ d) n).hom ≫ (B.balance m d n).hom ⊵ᵣ w := by
  apply (cancel_mono (A.rightIso m (d ⊙ₗ n) w).hom).mp
  rw [Category.assoc, Category.assoc, centralIso_right, right_balance, centralIso_right_assoc,
    left_balance_assoc, contract_comp, contract_comp]
  simp only [MonoidalLeftAction.actionHomRight_id, id_actionHomLeft, Category.id_comp]
  have r := e.right_action Z d m
  have l : (αₗ z d n).hom ≫ (h.iso (F.obj Z) (d ⊙ₗ n)).hom =
      ((F.obj Z).2.β d).hom ⊵ₗ n ≫ (αₗ d z n).hom ≫ d ⊴ₗ (h.iso (F.obj Z) n).hom ≫
        μₗ (actionRight N w) d n := by
    rw [h.left]
    simp only [centralActionIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  rw [l, ← contract_dinatural, Category.assoc, Category.assoc, ← r]

/-- The balanced natural isomorphism comparing left and right translations
after restricting them to the pure tensors `B(m,n)`. -/
def centralBalancedIso :
    B.postcompose (MonoidalLeftAction.actionLeft P Z.1) ≅ B.postcompose (actionRight P w) :=
  BalancedBifunctor.isoMk
    (NatIso.ofComponents (fun p => A.centralIso e h Z p.1 p.2)
      (by rintro ⟨m,n⟩ ⟨p,q⟩ a; exact A.centralIso_naturality e h Z a.1 a.2))
    (A.centralIso_balanced e h Z)

end CatLib.BalancedBifunctor.OuterActions
