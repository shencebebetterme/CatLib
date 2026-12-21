/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 12:56:21 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.BalancedFibres

/-! # Nonvanishing on homogeneous pure tensors -/

@[expose] public section
noncomputable section
namespace CatLib.GelakiNaidu
open CategoryTheory MonoidalCategory Limits GradedVec
open GroupTheoreticalCategory TwistedGradedVec TwistedGradedVec.SubgroupDatum
open Subgroup
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
    {hω : IsAssociatorCocycle ω} {P : SubgroupDatum hω}
local notation "T" => TwistedGradedVec ω hω
local notation "L" => TwistedGradedVec.homogeneousLine ω hω
local notation "D" => Bimod P.alg P.alg
local notation "N" => normalizer (P.H : Set G)
local notation "Ω" => (fun a b c => (ω a b c)⁻¹)

open MonoidalLeftAction tensorByBimodule
open scoped MonoidalLeftAction

variable {M Q : Bimod P.alg P.alg} {x y : G}

omit [Finite G] in
private theorem iso_nonzero {U V : T} (i : U ≅ V) {a : G} {w : U.obj.obj ⟨a⟩}
    (nw : w ≠ 0) : i.hom.hom.app ⟨a⟩ w ≠ 0 := by
  intro z
  have e := congrArg (fun m : U ⟶ U => m.hom.app ⟨a⟩ w) i.hom_inv_id
  change i.inv.hom.app ⟨a⟩ (i.hom.hom.app ⟨a⟩ w) = w at e
  rw [z,map_zero] at e
  exact nw e.symm

/-- A free right line gives a nonzero simple tensor in any occupied
degree of the second factor. -/
theorem exists_pair_ne_zero (hx : HasDegree M x) (i : IsTensorInvertible M)
    {w : fiber Q y} (nw : w ≠ 0) :
    ∃ v : fiber M x, pair M Q rfl v w ≠ 0 := by
  let R := RightModules.regular P.alg.X
  obtain ⟨f⟩ := hx.right_iso i
  let e : L x ⊙ₗ R ≅ Bimodule.right M := f
  let F := tensorByBimodule Q
  let U := (rightModuleMonad P.alg.X).forget
  let l := underlyingLineator Q R (L x)
  let j := l ≪≫ U.mapIso (F.mapIso e)
  have eq : e.hom.f ▷ Q.X ≫ Bimodule.tensorProjection M Q =
      (α_ (L x) R.A Q.X).hom ≫ (L x) ◁ π Q R ≫ j.hom := by
    dsimp only [j,Iso.trans_hom]
    rw [π_lineator_assoc,Iso.hom_inv_id_assoc]
    exact (π_map Q e.hom).symm
  let z := P.basis 1
  let u := (π Q R).hom.app ⟨y⟩ (pureTensor P.alg.X.obj Q.X.obj (one_mul y) z w)
  have nz : u ≠ 0 := by
    intro hz
    have a := congrArg (fun m : P.alg.X ⊗ Q.X ⟶ Q.X =>
      m.hom.app ⟨y⟩ (pureTensor P.alg.X.obj Q.X.obj (one_mul y) z w))
      (ModuleFunctor.π_evaluateTensorIso Q)
    change (ModuleFunctor.evaluateTensorIso Q).hom.hom.hom.app ⟨y⟩ u =
      left Q 1 (one_mul y) w at a
    rw [hz,map_zero] at a
    exact left_ne_zero Q 1 (one_mul y) nw a.symm
  have p := evaluate_assoc _ _ _ _ eq (mul_one x) rfl (one_mul y) rfl (lineVector x) z w
  refine ⟨e.hom.f.hom.app ⟨x⟩
    (pureTensor (L x).obj P.alg.X.obj (mul_one x) (lineVector x) z),?_⟩
  refine fun h => ?_
  apply smul_ne_zero (Units.ne_zero (ω x 1 y))
    (iso_nonzero j ((lineLeftFiber (F.obj R).A.obj (show x*y=x*y from rfl)).map_ne_zero_iff.mpr nz))
  exact p.symm.trans h

end CatLib.GelakiNaidu
