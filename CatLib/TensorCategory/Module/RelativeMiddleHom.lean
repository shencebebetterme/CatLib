/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:25:39 +08:00
-/
module

public import CatLib.TensorCategory.Module.CentralOrbit
public import CatLib.TensorCategory.Module.RelativeContractionEquiv
public import CatLib.TensorCategory.Module.RelativeMiddle

/-! # Morphisms between middle insertion functors

Natural families of maps between two insertions are represented by the
central induction of the internal Hom of the right-hand entries.

See Kong–Zheng, *The center functor is fully faithful*, §3,
and quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
open CentralEnd
attribute [local instance] monoidalOppositeLeftAction FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace BalancedBifunctor
variable {C M N P D : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
  [Category* P] [Category* D] [MonoidalRightAction C M] [MonoidalLeftAction C N]
  (B : BalancedBifunctor C M N P) {X : C} {n q : N} (a : X ⊙ₗ n ⟶ q)
  (F G : D ⥤ M)

local notation "R" => MonoidalRightAction.actionRight M X

theorem contract_natural {d e : D} (f : d ⟶ e)
    (r : F.obj d ⟶ G.obj d ⊙ᵣ X) (s : F.obj e ⟶ G.obj e ⊙ᵣ X) :
    B.contract X (F.map f ≫ s) a = (F ⋙ B.first n).map f ≫ B.contract X s a ∧
    B.contract X (r ≫ G.map f ⊵ᵣ X) a = B.contract X r a ≫ (G ⋙ B.first q).map f := by
  constructor
  · change (B.first n).map (_ ≫ _) ≫ _ = (B.first n).map _ ≫ (B.first n).map _ ≫ _
    rw [Functor.map_comp, assoc]
  · have w : (B.second (G.obj d)).map a ≫ (B.first q).map (G.map f) =
        (B.first (X ⊙ₗ n)).map (G.map f) ≫ (B.second (G.obj e)).map a := by
      simp [first, second, ← Functor.map_comp]
    change (B.first n).map (_ ≫ _) ≫ _ = (_ ≫ _ ≫ (B.second _).map a) ≫ (B.first q).map _
    rw [Functor.map_comp, assoc, assoc, assoc, w]
    erw [B.balance_first_assoc]
    rfl

/-- Contraction commutes with families in the left variable. -/
def contractNat (α : F ⟶ G ⋙ (R)) : F ⋙ B.first n ⟶ G ⋙ B.first q where
  app d := B.contract X (α.app d) a
  naturality {d e} f := by
    obtain ⟨l,r⟩ := B.contract_natural a F G f (α.app d) (α.app e)
    exact l.symm.trans ((congrArg (fun x => B.contract X x a) (α.naturality f)).trans r)

theorem contractNat_bijective (h : ∀ (m p : M),
    Function.Bijective (fun f : m ⟶ p ⊙ᵣ X => B.contract X f a)) :
    Function.Bijective (B.contractNat a F G) := by
  constructor
  · intro α β e
    ext d
    exact (h _ _).1 (NatTrans.congr_app e d)
  · intro α
    choose r e using fun d => (h _ _).2 (α.app d)
    refine ⟨⟨r, ?_⟩, NatTrans.ext (funext e)⟩
    intro d d' f
    apply (h _ _).1
    obtain ⟨u,v⟩ := B.contract_natural a F G f (r d) (r d')
    exact u.trans ((congrArg (_ ≫ ·) (e d')).trans
      ((α.naturality f).trans ((congrArg (· ≫ _) (e d).symm).trans v.symm)))

end BalancedBifunctor

namespace RelativeDeligneTensorProduct
universe v z
variable {k : Type*} [Field k] {C : Type*} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M N P : Type (max v z)} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalRightAction C M] [LinearModuleCategory Cᴹᵒᵖ M k]
    [Category.{v} N] [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction C N] [LinearModuleCategory C N k]
    [Category.{v} P] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{v,max v z} (C := C) (M := M) (N := N) (P := P) k)
    (m p : M) {n q : N} {Y : C} (a : ModuleInternalHom C n q Y) (U : Presentation C)

local notation "Z" => centralInductionObj U Y
local notation "L" => DualModuleCategory.orbitAdjunction (C := Cᴹᵒᵖ) k p

def middleHom : (m ⟶ p ⊙ᵣ U.obj Y) ≃ ((T.middle m n).obj ⟶ (T.middle p q).obj) :=
  (translateEquiv (L) m U Y).trans (Equiv.ofBijective _
    (T.tensor.obj.contractNat_bijective a.eval (rightOrbit C m) (rightOrbit C p)
      (fun x y => T.contract_bijective x y a)))

theorem middleHom_app (f : m ⟶ p ⊙ᵣ U.obj Y) (d : C) :
    (T.middleHom m p a U f).app d =
      T.tensor.obj.contract (U.obj Y)
        (f ⊵ᵣ d ≫ (αᵣ p (U.obj Y) d).inv ≫ p ⊴ᵣ ((Z).2.β d).hom ≫ (αᵣ p d (U.obj Y)).hom)
        (endCounit U Y ⊵ₗ n ≫ a.eval) := by
  change T.tensor.obj.contract Y ((translateEquiv (L) m U Y f).app d) _ = _
  rw [translateEquiv_app, ← T.tensor.obj.contract_dinatural]
  simp only [assoc]

end RelativeDeligneTensorProduct
end CatLib
