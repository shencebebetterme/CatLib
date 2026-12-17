/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:03:17 +08:00
-/
module

public import CatLib.TensorCategory.Module.TripleRightBalance
public import CatLib.TensorCategory.Module.GeneratorLineators
public import CatLib.TensorCategory.Module.SliceLineator
public import CatLib.TensorCategory.Module.RightLinearOpposite

/-!
# Right linearity of the comparison of universal triple products

Transporting the lineator through a balanced comparison defines a map
on every generator `V(U(m,n),p)`. The two balancing identities give
descent to `X`, and compatibility on the last-variable slices supplies
the unit and associativity axioms for the resulting right action.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleTensorProduct
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
open Functor.LaxLeftLinear BalancedBifunctor.TripleRight
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u v
variable {k : Type*} [Field k] {C D E K N P : Type*} {M L R X Y : Type u}
    [Category* C] [Category* D] [Category* E] [Category* K]
    [Category.{v} M] [Category* N] [Category* P] [Category.{v} L] [Category.{v} R] [Category.{v} X] [Category.{v} Y]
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
    [Abelian M] [Abelian N] [Abelian P] [Abelian L] [Abelian R] [Abelian X] [Abelian Y]
    [Linear k M] [Linear k N] [Linear k P] [Linear k L] [Linear k R] [Linear k X] [Linear k Y]
    (U : BimoduleTensorProduct.{v,u} k C D E M N L)
    (V : BimoduleTensorProduct.{v,u} k C E K L P X)
    (W : BimoduleTensorProduct.{v,u} k D E K N P R)
    (S : BimoduleTensorProduct.{v,u} k C D K M R Y)
    (rightM : ∀ d : D, rightExactLinear k M M (actionRight M d))
    (rightL : ∀ x : E, rightExactLinear k L L (actionRight L x))
    (rightX : ∀ A : K, rightExactLinear k X X (actionRight X A))
    (rightY : ∀ A : K, rightExactLinear k Y Y (actionRight Y A))
    (J : X ⥤ Y) (hJ : rightExactLinear k X Y J)
    (α : U.tensor.obj.tripleLeft V.tensor.obj ⋙ J ≅ W.tensor.obj.tripleRight S.tensor.obj)
local notation "mn" m:max n:max => U.tensor.obj.toFunctor.obj (m,n)
local notation "np" n:max p:max => W.tensor.obj.toFunctor.obj (n,p)
local notation "lhs" m:max n:max p:max => V.tensor.obj.toFunctor.obj (mn m n,p)
local notation "gen" => BalancedGenerators.mul (BalancedGenerators.mul
  (BalancedGenerators.single C D M) U.outer) V.outer
local notation "act" A:max => MonoidalLeftAction.actionLeft X A
local notation "μ" A:max i:max => lineator V.outer W.outer S.outer J α A i
variable
    (bal₁ : ∀ d m n p,
      J.map ((V.tensor.obj.first p).map (U.tensor.obj.balance m d n).hom) ≫ α.hom.app (m,d ⊙ₗ n,p) =
        α.hom.app (m ⊙ᵣ d,n,p) ≫ (S.tensor.obj.balance m d (W.tensor.obj.toFunctor.obj (n,p))).hom ≫
          (S.tensor.obj.second m).map (W.outer.leftIso d n p).hom)
    (bal₂ : ∀ x m n p,
      J.map ((V.tensor.obj.first p).map (U.outer.rightIso m n x).inv ≫
        (V.tensor.obj.balance (U.tensor.obj.toFunctor.obj (m,n)) x p).hom) ≫ α.hom.app (m,n,x ⊙ₗ p) =
      α.hom.app (m,n ⊙ᵣ x,p) ≫ (S.tensor.obj.second m).map (W.tensor.obj.balance n x p).hom)

include rightM rightL in
theorem triple_dense : (gen).IsDense k :=
  ((BalancedGenerators.single_isDense (C := C) (D := D) (M := M) k).mul U rightM).mul V rightL

include rightM rightL rightX rightY hJ bal₁ bal₂ in
/-- Descend the transported lineator at one fixed acting object `A`. -/
theorem triple_right_iso (A : K) :
    ∃ i : J ⋙ actionRight Y A ≅ actionRight X A ⋙ J,
      ∀ m n p, i.hom.app (lhs m n p) = (μ A (m,n,p)).hom := by
  let h := U.triple_dense V rightM rightL
  have t := h.liftIso (rightExactLinear_comp k Y hJ (rightY A))
    (rightExactLinear_comp k Y (rightX A) hJ)
    (fun i => μ A (i.1.1,i.1.2,i.2))
  suffices ∀ (i j : (M × N) × P) f, (gen).arrow i j f →
      J.map f ⊵ᵣ A ≫ (μ A (j.1.1,j.1.2,j.2)).hom =
        (μ A (i.1.1,i.1.2,i.2)).hom ≫ J.map (f ⊵ᵣ A) by
    obtain ⟨e,he⟩ := t this
    exact ⟨e, fun m n p => he ((m,n),p)⟩
  intro i j f hf
  cases hf with
  | first i j f hf p =>
    cases hf with
    | first m m' f _ n =>
      exact naturality V.outer W.outer S.outer J α A (f ×ₘ (𝟙 n ×ₘ 𝟙 p))
    | second m f =>
      exact naturality V.outer W.outer S.outer J α A (𝟙 m ×ₘ (f ×ₘ 𝟙 p))
    | balance m d n =>
      have eq : ((BalancedGenerators.single C D M).shift U.tensor.obj m d n).hom =
          (U.tensor.obj.balance m d n).hom := by
        change (U.tensor.obj.first n).map (𝟙 _) ≫ _ = _
        rw [(U.tensor.obj.first n).map_id, Category.id_comp]
        rfl
      erw [eq]
      exact first_balance V.outer W.outer S.outer J α A bal₁ d m n p
  | second i f =>
    have w := naturality V.outer W.outer S.outer J α A (𝟙 i.1 ×ₘ (𝟙 i.2 ×ₘ f))
    change J.map (V.tensor.obj.toFunctor.map (U.tensor.obj.toFunctor.map (𝟙 i) ×ₘ f)) ⊵ᵣ A ≫ _ =
      _ ≫ J.map (V.tensor.obj.toFunctor.map (U.tensor.obj.toFunctor.map (𝟙 i) ×ₘ f) ⊵ᵣ A) at w
    rw [U.tensor.obj.toFunctor.map_id] at w
    exact w
  | balance i x p =>
    exact second_balance U.outer V.outer W.outer S.outer J α A bal₂ x i.1 i.2 p

/-- The lineator on the last-variable slice of the right-associated product. -/
def rightSlice (m : M) (n : N) : ModuleFunctor Kᴹᵒᵖ P Y :=
  letI := W.outer.rightLinear n
  letI := S.outer.rightLinear m
  (ModuleFunctor.ofRightLinear K (W.tensor.obj.second n)).comp
    (ModuleFunctor.ofRightLinear K (S.tensor.obj.second m))

/-- The lineator on the corresponding slice of the left-associated product. -/
def leftSlice (m : M) (n : N) : ModuleFunctor Kᴹᵒᵖ P X :=
  letI := V.outer.rightLinear (mn m n)
  ModuleFunctor.ofRightLinear K (V.tensor.obj.second (mn m n))

/-- Restrict the comparison isomorphism to one slice. -/
def sliceComparison (m : M) (n : N) :
    (U.leftSlice V m n).toFunctor ⋙ J ≅ (W.rightSlice S m n).toFunctor :=
  NatIso.ofComponents (fun p => α.app (m,n,p)) (by
    intro p q f
    have eq := α.hom.naturality (𝟙 m ×ₘ (𝟙 n ×ₘ f))
    change J.map (V.tensor.obj.toFunctor.map (U.tensor.obj.toFunctor.map (𝟙 (m,n)) ×ₘ f)) ≫ _ = _ at eq
    rw [U.tensor.obj.toFunctor.map_id] at eq
    exact eq)

include rightM rightL rightX rightY hJ bal₁ bal₂ in
/-- The comparison carries a right module structure making the right
outer action square commute on all pure triples. -/
theorem exists_triple_right :
    ∃ l : J.LeftLinear Kᴹᵒᵖ, letI := l; ∀ A m n p, (μₗ J (mop A) (lhs m n p) ≫ J.map (V.outer.rightIso (mn m n) p A).hom) ≫
          α.hom.app (m,n,p ⊙ᵣ A) =
        α.hom.app (m,n,p) ⊵ᵣ A ≫ (S.outer.rightIso m (np n p) A).hom ≫
          (S.tensor.obj.second m).map (W.outer.rightIso n p A).hom := by
  choose i hi using U.triple_right_iso V W S rightM rightL rightX rightY J hJ α bal₁ bal₂
  let a : ∀ A : Kᴹᵒᵖ, J ⋙ MonoidalLeftAction.actionLeft Y A ≅ act A ⋙ J := fun A => i A.unmop
  have r (m : M) (n : N) (A : Kᴹᵒᵖ) (p : P) :
      (a A).hom.app (lhs m n p) ≫ J.map (V.outer.rightIso (mn m n) p A.unmop).hom ≫
        α.hom.app (m,n,p ⊙ᵣ A.unmop) =
      α.hom.app (m,n,p) ⊵ᵣ A.unmop ≫ (S.outer.rightIso m (np n p) A.unmop).hom ≫
        (S.tensor.obj.second m).map (W.outer.rightIso n p A.unmop).hom := by
    dsimp only [a]
    rw [hi]
    exact lineator_eq V.outer W.outer S.outer J α A.unmop (m,n,p)
  have h := U.triple_dense V rightM rightL
  refine ⟨leftLinearOfGenerators (gen).obj h.ext J hJ
    (fun A : Kᴹᵒᵖ => rightX A.unmop) (fun A : Kᴹᵒᵖ => rightY A.unmop) a ?_ ?_ ?_, ?_⟩
  · rintro A B f ⟨⟨m,n⟩,p⟩
    exact SliceLineator.naturality _ _ J (U.sliceComparison V W S J α m n) a (r m n) f p
  · rintro A B ⟨⟨m,n⟩,p⟩
    exact SliceLineator.associativity _ _ J (U.sliceComparison V W S J α m n) a (r m n) A B p
  · rintro ⟨⟨m,n⟩,p⟩
    exact SliceLineator.unit _ _ J (U.sliceComparison V W S J α m n) a (r m n) p
  · intro A m n p
    rw [Category.assoc]
    exact r m n (mop A) p

end CatLib.BimoduleTensorProduct
