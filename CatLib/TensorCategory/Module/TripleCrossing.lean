/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:38:46 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedTriple
public import CatLib.TensorCategory.Module.BalancedCentralTranslations

/-!
# The crossing square for a bimodule reassociation

Intertwining both outer actions and the two balancings suffices to
intertwine iterated central translations. The proof moves the comparison
through the three legs of a pure tensor using ordinary naturality, with
the four structure squares inserted between them.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D E K M N P L R X : Type*} [Category* C] [Category* D] [Category* E] [Category* K]
    [Category* M] [Category* N] [Category* P] [Category* L] [Category* R] [Category* X]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory K]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction E P] [MonoidalRightAction K P]
    [MonoidalLeftAction C L] [MonoidalRightAction E L]
    [MonoidalLeftAction D R] [MonoidalRightAction K R]
    [MonoidalLeftAction C X] [MonoidalRightAction K X]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory E K P]
    [BimoduleCategory C E L] [BimoduleCategory D K R] [BimoduleCategory C K X]
    {U : BalancedBifunctor D M N L} {V : BalancedBifunctor E L P X}
    {W : BalancedBifunctor E N P R} {S : BalancedBifunctor D M R X}

local notation "mn" m:max n:max => U.toFunctor.obj (m,n)
local notation "np" n:max p:max => W.toFunctor.obj (n,p)
variable (u : U.OuterActions C E) (v : V.OuterActions C K)
    (w : W.OuterActions D K) (s : S.OuterActions C K) (α : U.tripleLeft V ≅ W.tripleRight S)

section
omit [BimoduleCategory D E N]

@[reassoc] theorem triple_naturality_first {m m' : M} (a : m ⟶ m') (n : N) (p : P) :
    (V.first p).map ((U.first n).map a) ≫ α.hom.app (m',n,p) =
      α.hom.app (m,n,p) ≫ (S.first (np n p)).map a := by
  have eq := α.hom.naturality (a ×ₘ 𝟙 (n,p))
  change _ = _ ≫ S.toFunctor.map (a ×ₘ W.toFunctor.map (𝟙 (n,p))) at eq
  rw [W.toFunctor.map_id] at eq
  exact eq

@[reassoc] theorem triple_naturality_middle (m : M) {n n' : N} (b : n ⟶ n') (p : P) :
    (V.first p).map ((U.second m).map b) ≫ α.hom.app (m,n',p) =
      α.hom.app (m,n,p) ≫ (S.second m).map ((W.first p).map b) :=
  α.hom.naturality (𝟙 m ×ₘ (b ×ₘ 𝟙 p))

@[reassoc] theorem triple_naturality_last (m : M) (n : N) {p p' : P} (c : p ⟶ p') :
    (V.second (mn m n)).map c ≫ α.hom.app (m,n,p') =
      α.hom.app (m,n,p) ≫ (S.second m).map ((W.second n).map c) := by
  have eq := α.hom.naturality (𝟙 m ×ₘ (𝟙 n ×ₘ c))
  change V.toFunctor.map (U.toFunctor.map (𝟙 (m,n)) ×ₘ c) ≫ _ = _ at eq
  rw [U.toFunctor.map_id] at eq
  exact eq

end

variable {u v w s α}
    {F : Center C ⥤ Center D} {G : Center D ⥤ Center E} {H : Center E ⥤ Center K}
    [F.Monoidal] [G.Monoidal] [H.Monoidal]
    (a : CentralTranslationComparison M (F ⋙ CenterOpposite.functor D))
    (b : CentralTranslationComparison N (G ⋙ CenterOpposite.functor E))
    (c : CentralTranslationComparison P (H ⋙ CenterOpposite.functor K))
    (d : CentralTranslationComparison L ((F ⋙ G) ⋙ CenterOpposite.functor E))
    (e : CentralTranslationComparison R ((G ⋙ H) ⋙ CenterOpposite.functor K))

/-- A comparison respecting both outer actions and both balancings commutes
with sliding `Z` past the three factors in order. -/
theorem IsReassociation.central (r : IsReassociation u v w s α)
    (Z : Center C) (m : M) (n : N) (p : P)
    (hd : (d.iso Z (mn m n)).hom = (u.centralIso a b Z m n).hom)
    (he : (e.iso (F.obj Z) (np n p)).hom = (w.centralIso b c (F.obj Z) n p).hom) :
    (v.centralIso d c Z (mn m n) p).hom ≫
        α.hom.app (m,n,p) ⊵ᵣ (H.obj (G.obj (F.obj Z))).1 =
      Z.1 ⊴ₗ α.hom.app (m,n,p) ≫ (s.centralIso a e Z m (np n p)).hom := by
  let A := (H.obj (G.obj (F.obj Z))).1
  apply (cancel_mono ((s.rightIso m (np n p) A).hom ≫
    (S.second m).map (w.rightIso n p A).hom)).mp
  simp only [Category.assoc]
  erw [← r.right A m n p, v.centralIso_right_assoc d c, s.centralIso_right_assoc a e,
    contract_eq, contract_eq, hd, he]
  simp only [OuterActions.centralIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  erw [← (S.second m).map_comp (w.rightIso n p A).inv, Iso.inv_hom_id,
    (S.second m).map_id, Category.comp_id, triple_naturality_last α,
    reassoc_of% r.balance₂, triple_naturality_middle_assoc α,
    reassoc_of% r.balance₁, triple_naturality_first_assoc α, reassoc_of% r.left]
  rfl

end CatLib.BalancedBifunctor
