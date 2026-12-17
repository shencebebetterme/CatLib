/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:35:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedGenerators

/-! # Descent through any number of relative products

Suppose the family `J` detects and extends transformations of right-exact
linear functors. The same is then true of `(i,n) ↦ T(J(i),n)`. First extend
in the `J` variable, and use detection to extend naturality in `n` and the
new balancing square. The relative Deligne universal property finishes
the descent. No associator for iterated relative products is required.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u v

namespace BalancedBifunctor
variable {D M N P A : Type*} [Category* D] [MonoidalCategory D] [Category* M] [Category* N]
    [Category* P] [Category* A] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    (B : BalancedBifunctor D M N P) {F G : P ⥤ A}

/-- Assemble transformations on `B(−,n)` into a balanced transformation
when they commute with the second variable and the balancing arrows. -/
def homOfFirst (s : ∀ n, B.first n ⋙ F ⟶ B.first n ⋙ G)
    (nat : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      F.map ((B.second m).map g) ≫ (s n').app m = (s n).app m ≫ G.map ((B.second m).map g))
    (bal : ∀ m d n, F.map (B.balance m d n).hom ≫ (s (d ⊙ₗ n)).app m =
      (s n).app (m ⊙ᵣ d) ≫ G.map (B.balance m d n).hom) :
    B.postcompose F ⟶ B.postcompose G where
  hom := {
    app p := (s p.2).app p.1
    naturality := by
      rintro ⟨m,n⟩ ⟨m',n'⟩ f
      have e : B.toFunctor.map f = (B.first n).map f.1 ≫ (B.second m').map f.2 := by
        change B.toFunctor.map f = B.toFunctor.map (f.1 ×ₘ 𝟙 _) ≫ B.toFunctor.map (𝟙 _ ×ₘ f.2)
        rw [← B.toFunctor.map_comp]
        exact congrArg B.toFunctor.map (CategoryTheory.Prod.hom_ext (by simp) (by simp))
      change F.map (B.toFunctor.map f) ≫ (s n').app m' = (s n).app m ≫ G.map (B.toFunctor.map f)
      rw [e, F.map_comp, G.map_comp, Category.assoc, nat, ← Category.assoc,
        ← Category.assoc ((s n).app m)]
      exact congrArg (· ≫ _) ((s n).naturality f.1) }
  comm := bal

end BalancedBifunctor

namespace BalancedGenerators
variable {k : Type*} [Field k] {C D E I N : Type*} {M P : Type u}
    [Category* C] [Category* D] [Category* E] [Category.{v} M] [Category* N] [Category.{v} P]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [MonoidalRightAction E N] [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    {J : BalancedGenerators C D I M} (hJ : J.IsDense k)
    (T : BimoduleTensorProduct.{v,u} k C D E M N P)
    (right : ∀ d : D, rightExactLinear k M M (MonoidalRightAction.actionRight M d))
    {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {F G : P ⥤ A} (hF : rightExactLinear k P A F) (hG : rightExactLinear k P A G)

local notation "b" => T.tensor.obj
local notation "R" d:max => MonoidalRightAction.actionRight M d

include hJ hF hG in
/-- Detect transformations after adjoining one more product factor. -/
theorem IsDense.mul_ext {s t : F ⟶ G}
    (h : ∀ i, s.app ((J.mul T.outer).obj i) = t.app ((J.mul T.outer).obj i)) :
    s = t := by
  let : PreservesFiniteColimits F := hF.1
  let : PreservesFiniteColimits G := hG.1
  let : F.Linear k := hF.2
  let : G.Linear k := hG.2
  apply T.toRelativeDeligneTensorProduct.natTrans_ext
  intro m n
  have e := hJ.ext (rightExactLinear_comp k A (F := (b).first n) (T.tensor.property.1 n) hF)
    (rightExactLinear_comp k A (F := (b).first n) (T.tensor.property.1 n) hG)
    (s := Functor.whiskerLeft ((b).first n) s) (t := Functor.whiskerLeft ((b).first n) t)
    (fun i => h (i,n))
  exact NatTrans.congr_app e m

include hJ hF hG in
private theorem second_naturality (s : ∀ n, (b).first n ⋙ F ⟶ (b).first n ⋙ G)
    {n n' : N} (f : n ⟶ n')
    (h : ∀ i, F.map (((b).second (J.obj i)).map f) ≫ (s n').app (J.obj i) =
      (s n).app (J.obj i) ≫ G.map (((b).second (J.obj i)).map f)) (m : M) :
    F.map (((b).second m).map f) ≫ (s n').app m =
      (s n).app m ≫ G.map (((b).second m).map f) := by
  have e := hJ.ext (rightExactLinear_comp k A (F := (b).first n) (T.tensor.property.1 n) hF)
    (rightExactLinear_comp k A (F := (b).first n') (T.tensor.property.1 n') hG)
    (s := Functor.whiskerRight ((b).firstMap f) F ≫ s n')
    (t := s n ≫ Functor.whiskerRight ((b).firstMap f) G) h
  exact NatTrans.congr_app e m

include hJ hF hG right in
private theorem balance_naturality (s : ∀ n, (b).first n ⋙ F ⟶ (b).first n ⋙ G)
    (d : D) (n : N)
    (h : ∀ i, F.map (J.shift (b) i d n).hom ≫ (s (d ⊙ₗ n)).app (J.obj i) =
      (s n).app (J.obj (J.right i d)) ≫ G.map (J.shift (b) i d n).hom) (m : M) :
    F.map ((b).balance m d n).hom ≫ (s (d ⊙ₗ n)).app m =
      (s n).app (m ⊙ᵣ d) ≫ G.map ((b).balance m d n).hom := by
  have e : Functor.whiskerRight ((b).balanceMap d n) F ≫ s (d ⊙ₗ n) =
      Functor.whiskerLeft (R d) (s n) ≫ Functor.whiskerRight ((b).balanceMap d n) G := by
    apply hJ.ext
      (rightExactLinear_comp k A (F := R d) (right d)
        (rightExactLinear_comp k A (F := (b).first n) (T.tensor.property.1 n) hF))
      (rightExactLinear_comp k A (F := (b).first (d ⊙ₗ n)) (T.tensor.property.1 _) hG)
    intro i
    let u := (J.rightIso i d).inv
    let v := ((b).balance (J.obj i) d n).hom
    change F.map v ≫ (s (d ⊙ₗ n)).app (J.obj i) = (s n).app (J.obj i ⊙ᵣ d) ≫ G.map v
    have w : F.map (((b).first n).map u) ≫ (s n).app (J.obj i ⊙ᵣ d) =
        (s n).app (J.obj (J.right i d)) ≫ G.map (((b).first n).map u) := (s n).naturality u
    apply (cancel_epi (F.map (((b).first n).map u))).mp
    rw [← Category.assoc, ← F.map_comp, ← Category.assoc _ ((s n).app _), w,
      Category.assoc, ← G.map_comp]
    exact h i
  exact NatTrans.congr_app e m

include hJ right in
/-- The balanced generators remain dense after tensoring with a new
bimodule category. This step can be iterated for words of any length. -/
theorem IsDense.mul : (J.mul T.outer).IsDense k := by
  constructor
  · intro A _ _ _ F G hF hG s t h
    exact hJ.mul_ext T hF hG h
  · intro A _ _ _ F G hF hG a h
    have slice (n : N) : ∃ s : (b).first n ⋙ F ⟶ (b).first n ⋙ G,
        ∀ i, s.app (J.obj i) = a (i,n) := by
      refine hJ.lift (rightExactLinear_comp k A (F := (b).first n) (T.tensor.property.1 n) hF)
        (rightExactLinear_comp k A (F := (b).first n) (T.tensor.property.1 n) hG)
        (fun i => a (i,n)) ?_
      intro i j f hf
      exact h _ _ _ (MulArrow.first i j f hf n)
    choose s hs using slice
    let u : (b).postcompose F ⟶ (b).postcompose G := (b).homOfFirst s
      (fun m _ _ g => second_naturality hJ T hF hG s g (fun i => by
        rw [hs, hs]
        exact h _ _ _ (MulArrow.second i g)) m)
      (fun m d n => balance_naturality hJ T right hF hG s d n (fun i => by
        rw [hs, hs]
        exact h _ _ _ (MulArrow.balance i d n)) m)
    let : PreservesFiniteColimits F := hF.1
    let : PreservesFiniteColimits G := hG.1
    let : F.Linear k := hF.2
    let : G.Linear k := hG.2
    obtain ⟨t,ht⟩ := T.toRelativeDeligneTensorProduct.exists_natTrans_of_restriction u
    exact ⟨t, fun i => (ht (J.obj i.1) i.2).trans (hs i.2 i.1)⟩

end BalancedGenerators
end CatLib
