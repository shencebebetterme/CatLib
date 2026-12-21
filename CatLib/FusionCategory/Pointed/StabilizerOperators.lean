/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 12:03:17 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.StabilizerCharacter
public import CatLib.FusionCategory.Pointed.DoubleCosetSimples
public import CatLib.GroupTheory.Naidu.CorrectedProduct

/-! # The operators of Gelaki–Naidu (2) on the represented fibres

The categorical associator here is the inverse of the one printed
in the three identities preceding (2). A right action of the opposite
stabilizer is a left action of the stabilizer.
-/

@[expose] public section
noncomputable section
namespace CatLib.GelakiNaidu
open CategoryTheory MonoidalCategory Limits GradedVec GradedVec.SubgroupAlgebra
open GroupTheoreticalCategory TwistedGradedVec TwistedGradedVec.SubgroupDatum
open GroupIndicator MonoidalLeftAction
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
    {hω : IsAssociatorCocycle ω} {P : SubgroupDatum hω} (g : G)
local notation "T" => TwistedGradedVec ω hω
local notation "L" => TwistedGradedVec.homogeneousLine ω hω
local notation "S" => stabilizerAt P.H g
local notation "M" => RightModules P.alg.X
local notation "W" => LeftActionModules (RightModules P.alg.X) P.alg.X
local notation "V" => Functor.obj (Monad.free (rightModuleMonad P.alg.X)) (L g)
local notation "J" => leftActionMonad (RightModules P.alg.X) P.alg.X
local notation "I" => Functor.obj (Monad.free (J)) (V)
local notation "E" => Bimodule.actionModuleEquivalence P.alg P.alg

variable (P) in
/-- Equation (1) with the chosen opposite-group convention. -/
def scalar (s t : Sᵐᵒᵖ) : kˣ :=
  multiplierValue (fun a b c => (ω a b c)⁻¹) P.ψ g t.unop.val s.unop.val
    (back g t.unop)⁻¹ (back g s.unop)⁻¹

omit [Finite G] in
theorem scalar_eq (s t : Sᵐᵒᵖ) :
    scalar P g s t = GroupIndicator.beta (P := P) g t.unop s.unop := by
  simp only [scalar,multiplierValue,GroupIndicator.beta,Subgroup.coe_inv,Subgroup.coe_mul,inv_inv]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ac_rfl

omit [Finite G] in
theorem scalar_one (n : IsNormalizedAssociator ω) (u : P.ψ 1 1 = 1) (a : Sᵐᵒᵖ) :
    scalar P g 1 a = 1 ∧ scalar P g a 1 = 1 := by
  have l (x : P.H) : P.ψ 1 x = 1 := by simpa [u,n.left] using P.law.left_unit x
  have r (x : P.H) : P.ψ x 1 = 1 := by simpa [u,n.right] using P.law.right_unit x
  have b : back g (1 : S) = 1 := by ext; simp [back]
  simp [scalar_eq,GroupIndicator.beta,b,l,r,n.left,n.right,n.middle]

local instance preservesLeft :
    PreservesFiniteColimits (actionLeft M P.alg.X) := (actionLeft_exact P.alg.X).2

/-- Right adjunction on the line, then evaluation at its basis vector. -/
def point (X : M) : (V ⟶ X) ≃ₗ[k] X.A.obj.obj ⟨g⟩ :=
  (LinearAdjunction.homEquiv k (rightModuleMonad P.alg.X).adj (L g) X).symm.trans
    (fromLineLinearEquiv X.A g)

def evaluation (Y : W) : (I ⟶ Y) ≃ₗ[k] Y.A.A.obj.obj ⟨g⟩ :=
  (LinearAdjunction.homEquiv k (J).adj (V) Y).symm.trans (point g Y.A)

theorem point_comp {X Y : M} (f : V ⟶ X) (j : X ⟶ Y) :
    point g Y (f ≫ j) = j.f.hom.app ⟨g⟩ (point g X f) := rfl

def rightVector (s : S) : (V).A.obj.obj ⟨g*(back g s).val⟩ :=
  (V).a.hom.app _ (pureTensor (V).A.obj P.alg.X.obj rfl
    (point g (V) (𝟙 _)) (P.basis (back g s)))

theorem rightVector_map (s : S) (Y : W) (f : V ⟶ Y.A) :
    f.f.hom.app ⟨g*(back g s).val⟩ (rightVector g s) =
      right ((E).inverse.obj Y) (back g s) rfl (point g Y.A f) := by
  have e := congrArg (fun m : (V).A ⊗ P.alg.X ⟶ Y.A.A => m.hom.app ⟨g*(back g s).val⟩
    (pureTensor (V).A.obj P.alg.X.obj rfl (point g (V) (𝟙 _)) (P.basis (back g s)))) f.h.symm
  have v := whiskerRight_pureTensor (V).A.obj P.alg.X.obj rfl f.f.hom
    (point g (V) (𝟙 _)) (P.basis (back g s))
  have w : f.f.hom.app ⟨g⟩ (point g (V) (𝟙 _)) = point g Y.A f :=
    (point_comp g (𝟙 _) f).symm.trans (by rw [Category.id_comp])
  change _ = pureTensor Y.A.A.obj P.alg.X.obj rfl
    (f.f.hom.app ⟨g⟩ (point g (V) (𝟙 _))) (P.basis (back g s)) at v
  rw [w] at v
  exact e.trans (congrArg (Y.A.a.hom.app ⟨g*(back g s).val⟩) v)

end CatLib.GelakiNaidu
